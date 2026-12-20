import Peanis.Notation

/- Named lemmas are closed PA certificates. References become ordinary hypotheses
   and specializations. The final proof contains no name lookup or trusted import. -/
namespace Peanis.Protocol
set_option genInjectivity false
set_option genSizeOf false
open Lean

structure Entry where
  name : String
  goal : Form
  notationJson : Json
  script : Json
  path : Array Nat

abbrev Bindings := List (String × Form)

/-- Only ordinary catalog entries are available to the semiring tactic. -/
def ringLemmas := ["zero_add", "add_assoc", "add_comm", "add_left_comm",
  "zero_mul", "one_mul", "mul_one", "mul_assoc", "mul_comm", "mul_add", "add_mul"]

/-- Flat proofs are topologically ordered. Self-references and forward references
    therefore cannot supply a hypothesis to the current proof. -/
partial def uses (j : Json) : List String :=
  if j == .str "ring" || j == .str "auto" then ringLemmas else
  match args j with
  | .str "use" :: .str name :: _ => [name]
  | children => (children.flatMap uses).eraseDups

def readEntries (rows : Json) (builtin : Bool) : Except String (List Entry) := do
  let mut out := #[]
  let mut seen := []
  for row in (← rows.getArr?) do
    let [.str name, target, script] := args row
      | throw "a library entry must be [name,formula,proof]"
    if name.isEmpty || seen.contains name then throw s!"invalid or duplicate lemma: {name}"
    let goal ← readForm target
    if !(goal.scoped 0 0 && goal.firstOrder) then
      throw s!"lemma {name} requires a closed PA formula"
    let path := if builtin then #[] else #[2, 1, out.size, 2]
    out := out.push ({name, goal, notationJson := target, script, path} : Entry)
    seen := name :: seen
  return out.toList

def arithmetic : Except String (List Entry) := do
  let core ← (← Json.parse (include_str "Arithmetic.json")).getArr?
  let analysis ← (← Json.parse (include_str "Analysis.json")).getArr?
  readEntries (.arr (core ++ analysis)) true

/-- Retain the transitive closure of referenced builtins, once per declaration.
    Every local declaration is checked, even if the final proof omits it. -/
def link (entries : List Entry) (locals : List Entry) (body : Json) :
    Except String (List Entry) := do
  let mut needed := uses body
  for row in locals do
    if entries.any (·.name == row.name) then throw s!"reserved lemma name: {row.name}"
    needed := uses row.script ++ needed
  let mut result := locals
  for row in entries.reverse do
    if needed.contains row.name then
      result := row :: result
      needed := (uses row.script ++ needed).eraseDups
  return result

/-- Instantiation proceeds from the outermost quantifier inward. -/
def specialize (q : Form) (d : Proof) : List Term → Option (Form × Proof)
  | [] => some (q, d)
  | t :: ts =>
    match q with
    | .allN p => specialize (p.atN t) (.specN p t d) ts
    | _ => none

def lookup (names : Bindings) (id : String) : Option Form :=
  (names.find? (fun kv => kv.1 == id)).map Prod.snd

def arity : Form → Nat
  | .allN p => arity p + 1
  | _ => 0

def Entry.short (row : Entry) : Json :=
  Json.mkObj [("name", row.name), ("arity", arity row.goal)]

def Entry.info (row : Entry) : Json :=
  Json.mkObj [("name", row.name), ("goal", formJson row.goal),
    ("notation", row.notationJson), ("arity", arity row.goal),
    ("uses", toJson (uses row.script)), ("theory", "pa")]

end Peanis.Protocol

import Peanis.Export
import Peanis.Automation
import Peanis.Conservation
import Peanis.Self.Reflection

namespace Peanis.Protocol
set_option genInjectivity false
set_option genSizeOf false
open Lean

structure Goal where
  mode : Theory
  ctx : List Form
  target : Form
  path : Array Nat
  names : Bindings := []

def Goal.child (g : Goal) (i : Nat) (p : Form) (ctx := g.ctx) : Goal :=
  { g with ctx, target := p, path := g.path.push i }

def Goal.issue (g : Goal) (reason : String) (actual : Option Form := none) : Json :=
  Json.mkObj [("path", toJson g.path), ("reason", reason), ("goal", formJson g.target),
    ("context", arr (g.ctx.map formJson)), ("claim", toJson (actual.map formJson))]

abbrev Decode := StateT (Array Json) (Except String)

private def issue (g : Goal) (msg : String) (p : Option Form := none) : Decode Proof := do
  modify (·.push (g.issue msg p))
  return .hole

private def form (j : Json) : Decode Form := liftM (readForm j)
private def tm (j : Json) : Decode Term := liftM (readTerm j)

private def law (g : Goal) (l : Law) : Decode Proof := do
  if g.target ≠ l.claim then return ← issue g "wrong_conclusion" l.claim
  return .law l

/-- Elaborate against the local goal so holes report all their siblings too.
    Paths are JSON array indices starting at the root of the request. -/
partial def proof (g : Goal) (j : Json) : Decode Proof := do
  let p := g.target
  if !g.mode.permits p then return ← issue g "outside_pa"
  if j == .str "?" then return ← issue g "hole"
  if let .str k := j then
    if ["auto", "ring", "simp", "induction"].contains k then
      match Auto.tactic k g.names g.ctx p with
      | .ok d =>
        if check g.mode g.ctx p d then return d
        return ← issue g "automation_certificate_rejected"
      | .error msg => return ← issue g msg
  if j == .str "hyp" then
    if check g.mode g.ctx p .hyp then return .hyp
    return ← issue g "missing_hypothesis"
  if j == .str "rfl" then
    let .eq a _ := p | return ← issue g "expected_equality"
    return ← law g (.refl a)
  match args j with
  | .str "use" :: .str name :: ts =>
    let some q := lookup g.names name | return ← issue g "unknown_or_forward_lemma"
    let some (r, d) := specialize q .hyp (← ts.mapM tm)
      | return ← issue g "too_many_arguments"
    if r ≠ p then return ← issue g "wrong_instance" r
    return d
  | [.str "receipt", rows] =>
    if g.mode ≠ .aca0 then return ← issue g "outside_pa"
    let d ← liftM (readReceipt rows)
    if !check g.mode g.ctx p d then return ← issue g "receipt_rejected"
    return d
  | [.str "rw", u, v, e, body] =>
    let a ← tm u
    let b ← tm v
    let q := Auto.abstractForm a 0 p
    if p ≠ q.atN a then return ← issue g "invalid_rewrite_motive"
    if p = q.atN b then return ← issue g "rewrite_no_change"
    let h ← proof (g.child 3 (.eq a b)) e
    let r ← proof (g.child 4 (q.atN b)) body
    return .subst q b a (Auto.Link.sym ⟨a,b,h⟩).d r
  | [.str "symm", d] =>
    let .eq a b := p | return ← issue g "expected_equality"
    return .subst (.eq (.var 0) b.up) b a (← proof (g.child 1 (.eq b a)) d) (.law (.refl b))
  | [.str "congr", t, u, v, d] =>
    let t ← tm t
    let a ← tm u
    let b ← tm v
    let x := t.sub (push a Term.var)
    let q := Form.eq x.up t
    if p ≠ q.atN b then return ← issue g "wrong_instance" (q.atN b)
    return .subst q a b (← proof (g.child 4 (.eq a b)) d) (.law (.refl x))
  | [.str "intro", d] =>
    let .imp a b := p | return ← issue g "expected_implication"
    return .intro (← proof (g.child 1 b (a :: g.ctx)) d)
  | [.str "gen", d] =>
    let .allN a := p | return ← issue g "expected_all"
    return .genN (← proof (g.child 1 a (g.ctx.map Form.upN)) d)
  | [.str "genS", d] =>
    let .allS a := p | return ← issue g "expected_allS"
    return .genS (← proof (g.child 1 a (g.ctx.map Form.upS)) d)
  | [.str "dne", d] => return .dne (← proof (g.child 1 p.neg.neg) d)
  | [.str "have", a, d, body] =>
    let a ← form a
    let lemmaProof ← proof (g.child 2 a) d
    let rest ← proof (g.child 3 p (a :: g.ctx)) body
    return .app a (.intro rest) lemmaProof
  | [.str "both", d, e] =>
    let .imp (.imp a (.imp b .bot)) .bot := p | return ← issue g "expected_conjunction"
    let l ← proof (g.child 1 a) d
    let r ← proof (g.child 2 b) e
    return .intro (.app b (.app a .hyp l) r)
  | [.str "left", other, d] =>
    let b ← form other
    let pair ← proof (g.child 2 (.conj p b)) d
    return .dne (.intro (.app (.imp p b.neg) pair (.intro (.intro (.app p .hyp .hyp)))))
  | [.str "right", other, d] =>
    let a ← form other
    let pair ← proof (g.child 2 (.conj a p)) d
    return .dne (.intro (.app (.imp a p.neg) pair (.intro (.intro (.app p .hyp .hyp)))))
  | [.str "obtain", q, d, e] =>
    let q ← form q
    let ex ← proof (g.child 2 (.exN q)) d
    let body ← proof (g.child 3 p.upN (q :: g.ctx.map Form.upN)) e
    return .dne (.intro (.app (.allN q.neg) ex (.genN (.intro (.app p.upN .hyp body)))))
  | [.str "obtainS", q, d, e] =>
    if g.mode ≠ .aca0 then return ← issue g "outside_pa"
    let q ← form q
    let ex ← proof (g.child 2 (.exS q)) d
    let body ← proof (g.child 3 p.upS (q :: g.ctx.map Form.upS)) e
    return .dne (.intro (.app (.allS q.neg) ex (.genS (.intro (.app p.upS .hyp body)))))
  | [.str "absurd", d] => return .dne (.intro (← proof (g.child 1 .bot) d))
  | [.str "witness", t, d] =>
    let .imp (.allN (.imp q .bot)) .bot := p | return ← issue g "expected_ex"
    let t ← tm t
    let instanceProof ← proof (g.child 2 (q.atN t) ((.allN q.neg) :: g.ctx)) d
    return .intro (.app (q.atN t) (.specN q.neg t .hyp) instanceProof)
  | [.str "witnessS", i, d] =>
    let .imp (.allS (.imp q .bot)) .bot := p | return ← issue g "expected_exS"
    let i ← liftM i.getNat?
    let instanceProof ← proof (g.child 2 (q.atS i) ((.allS q.neg) :: g.ctx)) d
    return .intro (.app (q.atS i) (.specS q.neg i .hyp) instanceProof)
  | [.str "mp", a, f, x] =>
    let a ← form a
    return .app a (← proof (g.child 2 (.imp a p)) f) (← proof (g.child 3 a) x)
  | [.str "spec", a, t, d] =>
    let a ← form a
    let t ← tm t
    if p ≠ a.atN t then return ← issue g "wrong_instance" (a.atN t)
    return .specN a t (← proof (g.child 3 (.allN a)) d)
  | [.str "specS", a, i, d] =>
    let a ← form a
    let i ← liftM i.getNat?
    if p ≠ a.atS i then return ← issue g "wrong_instance" (a.atS i)
    return .specS a i (← proof (g.child 3 (.allS a)) d)
  | [.str "subst", q, a, b, e, d] =>
    let q ← form q
    let a ← tm a
    let b ← tm b
    if p ≠ q.atN b then return ← issue g "wrong_instance" (q.atN b)
    return .subst q a b (← proof (g.child 4 (.eq a b)) e) (← proof (g.child 5 (q.atN a)) d)
  | [.str "trans", t, d, e] =>
    let .eq a b := p | return ← issue g "expected_equality"
    let t ← tm t
    let left ← proof (g.child 2 (.eq a t)) d
    let right ← proof (g.child 3 (.eq t b)) e
    return .subst (.eq a.up (.var 0)) t b right left
  | [.str "congrS", d] =>
    let .eq (.succ a) (.succ b) := p | return ← issue g "expected_successors"
    return .subst (.eq a.up.succ (.succ (.var 0))) a b
      (← proof (g.child 1 (.eq a b)) d) (.law (.refl a.succ))
  | [.str "induct", base, step] =>
    let .allN a := p | return ← issue g "expected_all"
    if !a.arith then return ← issue g "set_quantifier_in_induction"
    let b ← proof (g.child 1 (a.atN .zero)) base
    let s ← proof (g.child 2 a.step (a :: g.ctx.map Form.upN)) step
    return .app (.allN (.imp a a.step)) (.app (a.atN .zero) (.ind a) b) (.genN (.intro s))
  | [.str "ind", a] =>
    let a ← form a
    if !a.arith then return ← issue g "set_quantifier_in_induction"
    if p ≠ a.inductionAx then return ← issue g "wrong_conclusion" a.inductionAx
    return .ind a
  | [.str "comp", a] =>
    let a ← form a
    if !a.arith then return ← issue g "set_quantifier_in_comprehension"
    if p ≠ a.comprehension then return ← issue g "wrong_conclusion" a.comprehension
    return .comp a
  | [.str "inj", a, b] => law g (.injective (← tm a) (← tm b))
  | [.str "nz", a] => law g (.nonzero (← tm a))
  | [.str "add0", a] => law g (.addZero (← tm a))
  | [.str "addS", a, b] => law g (.addSucc (← tm a) (← tm b))
  | [.str "mul0", a] => law g (.mulZero (← tm a))
  | [.str "mulS", a, b] => law g (.mulSucc (← tm a) (← tm b))
  | _ => issue g "unknown_rule_or_arity"

structure Request where
  mode : Theory
  goal : Form
  cert : Proof
  issues : Array Json
  imports : List String := []
  printedGoal : Option Json := none
  estimate : Option Analysis.Estimate := none

def compile (m : Theory) (p : Form) (body : Json) (path : Array Nat)
    (rows : List Entry) (prune := false) : Except String Request := do
  let mut names : Bindings := []
  let mut ctx := []
  let mut defs : List (Form × Proof) := []
  for row in rows do
    let g : Goal := { mode := .pa, ctx, target := row.goal, path := row.path, names }
    let (d, issues) ← (proof g row.script).run #[]
    if !issues.isEmpty then
      if row.path.isEmpty then throw s!"invalid bundled lemma {row.name}: {Json.compress (.arr issues)}"
      return { mode := m, goal := p, cert := .hole, issues }
    if !check .pa ctx row.goal d then throw s!"checker rejected lemma: {row.name}"
    names := (row.name, row.goal) :: names
    ctx := row.goal :: ctx
    defs := (row.goal, d) :: defs
  let (bodyProof, issues) ← (proof { mode := m, ctx, target := p, path, names } body).run #[]
  -- Each let is a cut. All uses share the hypothesis of a single introduction.
  let assemble (xs : List (Entry × (Form × Proof))) :=
    xs.foldl (fun rest (_, a, d) => .app a (.intro rest) d) bodyProof
  let mut linked := rows.reverse.zip defs
  -- The solver initially has the entire semiring basis. Drop unused cuts only
  -- if the unchanged checker accepts the shorter proof. Keep all user entries.
  if prune && issues.isEmpty then
    for row in rows.reverse do
      if row.path.isEmpty then
        let smaller := linked.filter (·.1.name != row.name)
        if accept m p (assemble smaller) then linked := smaller
  return { mode := m, goal := p, cert := assemble linked, issues,
           imports := linked.reverse.map (·.1.name) }

def checkedEntries : Except String (List Entry) := do
  let rows ← arithmetic
  let checkAll ← compile .pa (.eq .zero .zero) "rfl" #[2] rows
  if !accept .pa checkAll.goal checkAll.cert then throw "library verification failed"
  return rows

def catalog (filterText : String) (compact := false) : Except String Json := do
  let rows ← checkedEntries
  let hits := rows.filter (fun row => row.name.contains filterText)
  let showRow := if compact then Entry.short else Entry.info
  return Json.mkObj [("ok", true), ("theory","pa"), ("lemmas", .arr (hits.map showRow).toArray)]

def describeInstance (name raw : String) : Except String Json := do
  let rows ← checkedEntries
  let some row := rows.find? (·.name == name) | throw "unknown_lemma"
  let terms ← (← Json.parse raw).getArr?
  let ts ← terms.toList.mapM readTerm
  let some (q,_) := specialize row.goal .hyp ts | throw "too_many_arguments"
  let script := arr (.str "use" :: .str name :: terms.toList)
  let deps ← link rows [] script
  let r ← compile .pa q script #[2] deps
  if !check .pa [] q r.cert then throw "specialization_failed"
  return Json.mkObj [("ok",true),("theory","pa"),("name",name),("closed",q.scoped 0 0),
    ("remaining",arity q),("goal",formJson q),("proof",script),("imports",toJson r.imports)]

def parse (s : String) : Except String Request := do
  let [.str mode, goal, d] := args (← Json.parse s)
    | throw "expected [theory,goal,proof]"
  let m ← match mode with
    | "pa" => pure Theory.pa
    | "aca0" => pure Theory.aca0
    | _ => throw "expected pa or aca0"
  let estimate ← readEstimate goal
  let p ← match estimate with
    | some e => pure e.form
    | none => readForm goal
  let g : Goal := { mode := m, ctx := [], target := p, path := #[2] }
  if !p.scoped 0 0 then
    return { mode := m, goal := p, cert := .hole,
             issues := #[{ g with path := #[1] : Goal }.issue "free_variable"] }
  let (locals, body, path) ← match args d with
    | [.str "library", rows, body] => pure (← readEntries rows false, body, #[2, 2])
    | _ => pure ([], d, #[2])
  let rows ← link (← arithmetic) locals body
  let r ← compile m p body path rows (ringLemmas.all (uses d).contains)
  if let .str "peanispeanis" :: _ := args goal then return { r with printedGoal := some goal }
  return { r with estimate }

def Request.ok (r : Request) := accept r.mode r.goal r.cert

def Request.report (r : Request) : Json :=
  Json.mkObj [("ok", r.ok), ("issues", .arr r.issues), ("imports", toJson r.imports),
    ("theory", if r.mode = .pa then "pa" else "aca0"),
    ("goal", match r.printedGoal with
      | some j => j
      | none => if r.goal = Mertens.target then "mertens" else formJson r.goal)]

/-- Serialize a fully expanded proof. No tactic names, library entries or
    side conditions are needed by another process to check this request. -/
def proofJson : Proof → Json
  | .hole => "?"
  | .hyp => "hyp"
  | .law l => match l with
    | .refl _ => "rfl"
    | .nonzero t => arr ["nz", termJson t]
    | .injective a b => arr ["inj", termJson a, termJson b]
    | .addZero t => arr ["add0", termJson t]
    | .addSucc a b => arr ["addS", termJson a, termJson b]
    | .mulZero t => arr ["mul0", termJson t]
    | .mulSucc a b => arr ["mulS", termJson a, termJson b]
  | .intro d => arr ["intro", proofJson d]
  | .app a f x => arr ["mp", formJson a, proofJson f, proofJson x]
  | .dne d => arr ["dne", proofJson d]
  | .genN d => arr ["gen", proofJson d]
  | .genS d => arr ["genS", proofJson d]
  | .specN q t d => arr ["spec", formJson q, termJson t, proofJson d]
  | .specS q i d => arr ["specS", formJson q, i, proofJson d]
  | .subst q a b e d => arr ["subst", formJson q, termJson a, termJson b, proofJson e, proofJson d]
  | .ind p => arr ["ind", formJson p]
  | .comp p => arr ["comp", formJson p]

def Request.expanded (r : Request) : Json :=
  arr [if r.mode = .pa then "pa" else "aca0", formJson r.goal, proofJson r.cert]

/-- Explicit, one-way conversion. A rejected input or a set-valued
    conclusion is never silently retried as a different theory. -/
def Request.conserve (r : Request) : Except String Request := do
  if r.mode ≠ .aca0 then throw "expected_aca0_source"
  if !r.ok then throw "rejected_source"
  if !r.goal.firstOrder then throw "expected_first_order_conclusion"
  let some d := Conservation.eliminate r.goal r.cert | throw "elimination_failed"
  let out : Request := { mode := .pa, goal := r.goal, cert := d, issues := #[], estimate := r.estimate }
  if !out.ok then throw "rejected_pa_output"
  return out

def Request.source (r : Request) : String := Export.source r.mode r.goal r.cert r.estimate

end Peanis.Protocol

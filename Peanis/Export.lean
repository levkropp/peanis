import Peanis.Translation
import Peanis.Sharing
import Peanis.Analysis.Semantics
import Peanis.Replay
import Peanis.Direct
import Peanis.Checked

namespace Peanis.Export
set_option genInjectivity false
set_option genSizeOf false

-- Terms and bound names come from syntax trees. No user-provided Lean text.
private def nameAt (prefixName : String) (depth i : Nat) : String :=
  prefixName ++ toString (depth - (i+1))

private def termText (n : Nat) : Term → String
  | .zero => "0"
  | .var i => nameAt "n" n i
  | .succ a => "(Nat.succ " ++ termText n a ++ ")"
  | .add a b => "(" ++ termText n a ++ " + " ++ termText n b ++ ")"
  | .mul a b => "(" ++ termText n a ++ " * " ++ termText n b ++ ")"

private def binder (q name : String) (i : Nat) (ty body : String) :=
  "(" ++ q ++ " " ++ name ++ toString i ++ " : " ++ ty ++ ", " ++ body ++ ")"

private def statement (n s : Nat) : Surface → String
  | .bot => "False"
  | .eq a b => "(" ++ termText n a ++ " = " ++ termText n b ++ ")"
  | .mem t i => "(" ++ nameAt "X" s i ++ " " ++ termText n t ++ ")"
  | .imp a b => "(" ++ statement n s a ++ " → " ++ statement n s b ++ ")"
  | .allN p => binder "∀" "n" n "Nat" (statement (n+1) s p)
  | .allS p => binder "∀" "X" s "Nat → Prop" (statement n (s+1) p)
  | .conj a b => "(" ++ statement n s a ++ " ∧ " ++ statement n s b ++ ")"
  | .exN p => binder "∃" "n" n "Nat" (statement (n+1) s p)
  | .exS p => binder "∃" "X" s "Nat → Prop" (statement n (s+1) p)

structure Table where
  ids : Std.HashMap String String := {}
  rows : Array String := #[]

abbrev Share := StateM Table String

def node (op : String) (args : List String := []) : Share := do
  let key := String.intercalate " " (op :: args)
  let t ← get
  if let some i := t.ids[key]? then return i
  let i := toString t.rows.size
  set ({ ids := t.ids.insert key i, rows := t.rows.push key } : Table)
  return i

private def index (i : Nat) := "n" ++ toString i

private def tm : Term → Share
  | .zero => node "z"
  | .var i => node "v" [index i]
  | .succ a => do node "s" [← tm a]
  | .add a b => do node "+" [← tm a, ← tm b]
  | .mul a b => do node "*" [← tm a, ← tm b]

private def fm : Form → Share
  | .bot => node "bot"
  | .eq a b => do node "=" [← tm a, ← tm b]
  | .mem t i => do node "in" [← tm t, index i]
  | .imp a b => do node "imp" [← fm a, ← fm b]
  | .allN p => do node "all" [← fm p]
  | .allS p => do node "allS" [← fm p]

private def law : Law → Share
  | .refl t => do node "refl" [← tm t]
  | .injective a b => do node "inj" [← tm a, ← tm b]
  | .nonzero t => do node "nz" [← tm t]
  | .addZero t => do node "add0" [← tm t]
  | .addSucc a b => do node "addS" [← tm a, ← tm b]
  | .mulZero t => do node "mul0" [← tm t]
  | .mulSucc a b => do node "mulS" [← tm a, ← tm b]

private def pf : Proof → Share
  | .hole => node "?"
  | .hyp => node "hyp"
  | .law l => do node "law" [← law l]
  | .intro d => do node "intro" [← pf d]
  | .app p f x => do node "mp" [← fm p, ← pf f, ← pf x]
  | .dne d => do node "dne" [← pf d]
  | .genN d => do node "gen" [← pf d]
  | .genS d => do node "genS" [← pf d]
  | .specN p t d => do node "spec" [← fm p, ← tm t, ← pf d]
  | .specS p i d => do node "specS" [← fm p, index i, ← pf d]
  | .subst p a b e d => do node "subst" [← fm p, ← tm a, ← tm b, ← pf e, ← pf d]
  | .ind p => do node "ind" [← fm p]
  | .comp p => do node "comp" [← fm p]

-- A finite tree cannot be a proper subtree of itself, so its root comes last.
private def shared (tree : Share) : String :=
  "peanis_table% \"" ++ String.intercalate "\n" (tree.run {}).2.rows.toList ++ "\""

-- Bundle the actual sources used for the metatheory. Imports between those
-- modules disappear because their declarations are emitted in dependency order.
def inlineModule (src : String) : String :=
  String.intercalate "\n" ((src.splitOn "\n").filter fun line => !(line.startsWith "import "))

private def library := String.intercalate "\n\n" ([
  include_str "Syntax.lean", include_str "Kernel.lean", include_str "Model.lean",
  include_str "Correctness.lean", include_str "Translation.lean", include_str "Sharing.lean"].map inlineModule)

private def analysisSource := "\n\n" ++ inlineModule (include_str "Analysis.lean")

private def estimateSupport := "\n\n" ++ String.intercalate "\n\n" ([
  include_str "Analysis/Integers.lean", include_str "Analysis/Semantics.lean"].map inlineModule)

private def termCode (t : Term) := "(" ++ shared (tm t) ++ ")"

-- Denominators built by the input grammar contain only successors and
-- products at the outer level. The resulting positivity proof is checked.
private def positiveCode : Term → String
  | .mul a b => "(Nat.mul_pos " ++ positiveCode a ++ " " ++ positiveCode b ++ ")"
  | _ => "(Nat.succ_pos _)"

private def signedCode (x : Analysis.Signed) : String :=
  "⟨" ++ termCode x.pos ++ ", " ++ termCode x.neg ++ "⟩"

private def ratCode (x : Analysis.RatExpr) : String :=
  "⟨" ++ signedCode x.num ++ ", " ++ termCode x.den ++ ", fun _ => " ++ positiveCode x.den ++ "⟩"

private def complexCode (x : Analysis.ComplexExpr) : String :=
  "⟨" ++ signedCode x.re ++ ", " ++ signedCode x.im ++ ", " ++ termCode x.den ++
    ", fun _ => " ++ positiveCode x.den ++ "⟩"

private def numeric : Term → Option Nat
  | .zero => some 0
  | .succ a => (numeric a).map Nat.succ
  | _ => none

-- Keep arithmetic unevaluated. In particular, large products of denominators
-- never have to be materialized to print a rational comparison.
private def quantity (t : Term) : String :=
  match numeric t with
  | some n => toString n
  | none => match t with
    | .add a b => "(" ++ quantity a ++ " + " ++ quantity b ++ ")"
    | .mul a b => "(" ++ quantity a ++ " * " ++ quantity b ++ ")"
    | .succ a => "(Nat.succ " ++ quantity a ++ ")"
    | _ => termText 0 t

private def crossText (x y : Analysis.RatExpr) :=
  "Int.subNatNat " ++ quantity x.num.pos ++ " " ++ quantity x.num.neg ++
    " * Int.ofNat " ++ quantity y.den

private def boundText (x y : Analysis.RatExpr) (r k : Term) :=
  "(" ++ crossText x y ++ " -\n      " ++ crossText y x ++ ").natAbs * (" ++
    quantity k ++ " + 1) ≤\n      " ++ quantity x.den ++ " * " ++ quantity y.den ++ " * " ++ quantity r

private def estimateDecl (est : Analysis.Estimate) : String :=
  let (ty,x,y,r,k,result) := match est with
    | .rat x y r k => ("RatExpr",ratCode x,ratCode y,r,k,boundText x y r k)
    | .complex x y r k => ("ComplexExpr",complexCode x,complexCode y,r,k,
        boundText x.real y.real r k ++ " ∧\n    " ++ boundText x.imag y.imag r k)
  let name := "Peanis.Analysis." ++ ty
  let compact := name ++ ".certified (x := lhs) (y := rhs) (r := radius) (k := precision) verified Peanis.emptyEnv"
  let fallback := if ty == "RatExpr" then "lhs.bound Peanis.emptyEnv rhs"
    else "lhs.real.bound Peanis.emptyEnv rhs.real (radius.eval Peanis.emptyEnv) (precision.eval Peanis.emptyEnv) ∧\n    lhs.imag.bound Peanis.emptyEnv rhs.imag"
  let claim := if result.utf8ByteSize > 65536 then
      fallback ++ " (radius.eval Peanis.emptyEnv) (precision.eval Peanis.emptyEnv)"
    else result
  "\nnoncomputable def lhs : " ++ name ++ " :=\n    " ++ x ++
    "\nnoncomputable def rhs : " ++ name ++ " :=\n    " ++ y ++
    "\nnoncomputable def radius : Peanis.Term := " ++ termCode r ++
    "\nnoncomputable def precision : Peanis.Term := " ++ termCode k ++
    "\n\ntheorem errorBound :\n    " ++ claim ++ " :=\n  " ++ compact ++
    "\n#print axioms errorBound\n\n"

-- Choose batch boundaries outside the checker. ReplayBlock.exactness
-- establishes the same checker equation for every possible partition.
private def cost : Proof → Nat
  | .app _ f x | .subst _ _ _ f x => cost f + cost x + 1
  | .dne d | .intro d | .genN d | .genS d | .specN _ _ d | .specS _ _ d => cost d + 1
  | _ => 1

private def cuts : Proof → List Nat
  | .app _ (.intro body) d => cost d :: cuts body
  | _ => []

private def batches (d : Proof) : List Nat := Id.run do
  let mut groups := []
  let mut count := 0
  let mut weight := 0
  for size in cuts d do
    if count > 0 && (count ≥ 24 || weight+size > 800) then
      groups := count :: groups
      count := 0
      weight := 0
    weight := weight + size
    count := count+1
  if groups.isEmpty then return []
  return (count :: groups).reverse

private def verification (mode : String) (ks : List Nat) : String := Id.run do
  let claim := "theorem verified : Peanis.accept " ++ mode ++ " target certificate := "
  let reduce := "by decide +kernel\n"
  if ks.isEmpty then return claim ++ reduce
  let mut out := "open Peanis.ReplayBlock\ntheorem goalOk : allowed " ++ mode ++ " target := " ++ reduce
  let mut proof := "finish " ++ mode ++ " target certificate goalOk"
  let mut state := "(start certificate)"
  let mut i := 0
  for k in ks do
    let part := "part" ++ toString i
    let result := "result" ++ toString i
    let args := state ++ " " ++ toString k
    out := out ++ "noncomputable def " ++ part ++ " := take " ++ mode ++ " " ++ args ++
      "\ntheorem " ++ result ++ " : " ++ part ++ ".passed := " ++ reduce
    proof := proof ++ "\n    (link " ++ mode ++ " target " ++ args ++ " " ++ result
    state := part ++ ".rest"
    i := i+1
  return out ++ "theorem bodyOk : done " ++ mode ++ " target " ++ state ++ " := " ++ reduce ++
    claim ++ "\n  " ++ proof ++ " bodyOk" ++ String.ofList (List.replicate i ')') ++ "\n"

def sourceWith (m : Theory) (p : Form) (d : Proof) (support evidence : String)
    (estimate : Option Analysis.Estimate := none) : String :=
  let modules := if support.isEmpty && estimate.isNone then "" else analysisSource
  let ks := batches d
  let helper := if ks.isEmpty then "" else "\n\n" ++ inlineModule (include_str "Replay.lean")
  let sequential := if ks.isEmpty then "" else "set_option Elab.async false\n"
  let (extra, theoremCode, auditName) := match estimate with
    | none => ("","","")
    | some e => (estimateSupport,estimateDecl e,", ``errorBound")
  let direct := statement 0 0 (translate p)
  let neg := statement 0 0 (negative p)
  -- For very large formulas, print the same semantic functions applied to
  -- the shared syntax. Unfolding them recovers the full Lean proposition.
  let compact := neg.utf8ByteSize > 65536 || direct.utf8ByteSize > 65536
  let unchanged := direct == neg
  let neg := if compact then "(Peanis.negative target).denote Peanis.emptyEnv" else neg
  let direct := if compact then
      if unchanged then neg else "(Peanis.translate target).denote Peanis.emptyEnv"
    else direct
  let exportDecl := if unchanged then
      "theorem exported :\n    " ++ direct ++ " :=\n  exportedNegative\n"
    else
      "theorem exported (em : ∀ P : Prop, P ∨ ¬P) :\n    " ++ direct ++
      " :=\n  Peanis.export_correct verified Peanis.emptyEnv em\n"
  "-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.\n" ++
  "import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n\n" ++ library ++ modules ++ extra ++ support ++ helper ++
  "\n\nnamespace Replay\n" ++ sequential ++ "set_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n" ++
  s!"def target : Peanis.Form :=\n  {shared (fm p)}\nnoncomputable def certificate : Peanis.Proof :=\n  {shared (pf d)}\n" ++
  verification (toString (repr m)) ks ++
  evidence ++ theoremCode ++ "theorem exportedNegative :\n    " ++ neg ++ " :=\n  Peanis.export_negative verified Peanis.emptyEnv\n\n" ++
  exportDecl ++ "\n#print axioms exportedNegative\n#print axioms exported\n" ++
  "open Lean in\nrun_cmd do\n  for n in [``exportedNegative, ``exported" ++ auditName ++ "] do\n" ++
  "    let deps ← collectAxioms n\n    unless deps.isEmpty do throwError \"unexpected axioms {deps}\"\n" ++
  "end Replay\n"

def source (m : Theory) (p : Form) (d : Proof) (estimate : Option Analysis.Estimate := none) : String :=
  sourceWith m p d "" "" estimate


/-- Optional direct stock PA replay prototype. The target and certificate
are the same generated constructor tables; a direct Derives witness is
emitted by untrusted meta code and checked as a closed official-kernel
declaration. There is no reliance on a compiled Boolean proof. Legacy
source remains unchanged for non-PA or estimate obligations. -/
def sourceDirect (p : Form) (d : Proof) : String :=
  let direct := statement 0 0 (translate p)
  let neg := statement 0 0 (negative p)
  let compact := neg.utf8ByteSize > 65536 || direct.utf8ByteSize > 65536
  let unchanged := direct == neg
  let neg := if compact then "(Peanis.negative target).denote Peanis.emptyEnv" else neg
  let direct := if compact then
      if unchanged then neg else "(Peanis.translate target).denote Peanis.emptyEnv"
    else direct
  let exportDecl := if unchanged then
      "theorem exported :\n    " ++ direct ++ " :=\n  exportedNegative\n"
    else
      "theorem exported (em : ∀ P : Prop, P ∨ ¬P) :\n    " ++ direct ++
      " :=\n  (Peanis.translation_iff em target Peanis.emptyEnv).mp (paSound Peanis.emptyEnv)\n"
  "-- Self-contained direct stock PA certificate (experimental). Use Lean 4.33.1.\n-- Receipt schema peanis/direct-pa/v1: direct Derives proof, no Replay.verified Bool theorem.\n" ++
  "import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\nimport Std.Data.HashMap\n\n" ++
  library ++ "\n\n" ++ inlineModule (include_str "Direct.lean") ++
  "\n\nnamespace Replay\nset_option Elab.async false\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n" ++
  s!"def target : Peanis.Form :=\n  {shared (fm p)}\nnoncomputable def certificate : Peanis.Proof :=\n  {shared (pf d)}\n" ++
  "run_cmd PeanisMeta.Direct.install ``target ``certificate `Replay.directProof\n" ++
  "theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=\n  ⟨rfl,rfl,directProof⟩\n" ++
  "theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=\n  Peanis.sound directProof ρ (fun _ mem => nomatch mem)\n" ++
  "theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa\n" ++
  "theorem exportedNegative :\n    " ++ neg ++ " :=\n  (Peanis.negative_iff target Peanis.emptyEnv).mp (paSound Peanis.emptyEnv)\n" ++
  exportDecl ++ "\n#print axioms directProof\n#print axioms paProof\n#print axioms paSound\n#print axioms paConsistent\n#print axioms exportedNegative\n#print axioms exported\n" ++
  "open Lean in\nrun_cmd do\n  for n in [``directProof, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do\n" ++
  "    let deps ← collectAxioms n\n    unless deps.isEmpty do throwError \"unexpected axioms {deps}\"\n" ++
  "end Replay\n"

/-- Conservative hybrid policy, using only the primitive certificate tree
size. The result chooses a proof producer, never a logical theory. -/
def preferChecked (d : Proof) : Bool := cost d >= 256

/-- Stock-only certificate-specific receipt, preserving the exact Peanis
accept theorem and all five remaining audited legacy semantic statements.
The producer is untrusted; the exact raw target/certificate and theorem
proof value are checked by official stock Lean. -/
private def checkedBody (p : Form) (d : Proof) : String :=
  let direct := statement 0 0 (translate p)
  let neg := statement 0 0 (negative p)
  let compact := neg.utf8ByteSize > 65536 || direct.utf8ByteSize > 65536
  let unchanged := direct == neg
  let neg := if compact then "(Peanis.negative target).denote Peanis.emptyEnv" else neg
  let direct := if compact then
      if unchanged then neg else "(Peanis.translate target).denote Peanis.emptyEnv"
    else direct
  let exportDecl := if unchanged then
      "theorem exported :\n    " ++ direct ++ " :=\n  exportedNegative\n"
    else
      "theorem exported (em : ∀ P : Prop, P ∨ ¬P) :\n    " ++ direct ++
      " :=\n  Peanis.export_correct verified Peanis.emptyEnv em\n"
  "\n\nnamespace Replay\nset_option Elab.async false\nset_option maxRecDepth 16384\nset_option maxHeartbeats 32000000\n" ++
  s!"def target : Peanis.Form :=\n  {shared (fm p)}\nnoncomputable def certificate : Peanis.Proof :=\n  {shared (pf d)}\n" ++
  "run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified\n" ++
  "theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=\n  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩\n" ++
  "theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=\n  Peanis.accept_sound verified ρ\n" ++
  "theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa\n" ++
  "theorem exportedNegative :\n    " ++ neg ++ " :=\n  Peanis.export_negative verified Peanis.emptyEnv\n" ++
  exportDecl ++ "\n#print axioms verified\n#print axioms paProof\n#print axioms paSound\n#print axioms paConsistent\n#print axioms exportedNegative\n#print axioms exported\n" ++
  "open Lean in\nrun_cmd do\n  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do\n" ++
  "    let deps ← collectAxioms n\n    unless deps.isEmpty do throwError \"unexpected axioms {deps}\"\n" ++
  "end Replay\n"


/-- The generated standalone source independently embeds all support.
Both receipt forms use literally the same checked proof body. -/
private def checkedStandalone (body : String) : String :=
  "-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.\n-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.\n" ++
  "import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\nimport Std.Data.HashMap\n\n" ++
  library ++ "\n\n" ++ inlineModule (include_str "Direct.lean") ++
  "\n\n" ++ inlineModule (include_str "Checked.lean") ++
  "\n" ++ body

def sourceChecked (p : Form) (d : Proof) : String :=
  checkedStandalone (checkedBody p d)

/-- The first official-stock verification may reuse the already-built
exact checker support. Independent standalone replay still uses the
self-contained artifact above. No generated target/proof body changes. -/
private def checkedLinked (body : String) : String :=
  "import Peanis.Export\nimport Peanis.Checked\n" ++ body

def sourceCheckedLinked (p : Form) (d : Proof) : String :=
  checkedLinked (checkedBody p d)

/-- Both exact source forms share one serialization of the certificate-specific
body. Standalone still embeds all support and requires independent stock replay. -/
def sourceCheckedPair (p : Form) (d : Proof) : String × String :=
  let body := checkedBody p d
  (checkedLinked body, checkedStandalone body)

end Peanis.Export

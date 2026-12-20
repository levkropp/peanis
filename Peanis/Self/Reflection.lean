import Peanis.Notation
import Peanis.Self.Execute
import Peanis.Self.Internal

/- Materialize an ordinary Peanis proof for a checker application. The
   arithmetic shape of pair duplicates its arguments, so this explicit
   expansion is for small inputs. The symbolic receipt has no such cost. -/
namespace Peanis.Protocol
open Lean
open Peanis.Self

def checkerJson := include_str "Checker.json"

private def expectRow (label : String) : Except String Execute.Rule := do
  for bucket in Execute.rules do
    for row in bucket do
      if row.name == label then return row
  throw s!"unknown checker rule: {label}"

private def readLine (prior : Array (Form × Proof)) (line : Json) :
    Except String (Form × Proof) := do
  let [.str name,params,deps] := args line | throw "expected [rule,parameters,premises]"
  let row ← expectRow name
  let some decl := row.address.select program | throw "invalid program address"
  let mut goal := decl.val.form
  let mut d := Proof.hyp
  for t in (← params.getArr?) do
    let .allN q := goal | throw s!"extra argument to {name}"
    let a ← readTerm t
    d := .specN q a d
    goal := q.atN a
  for i in (← deps.getArr?) do
    let .imp u v := goal | throw s!"unexpected premise for {name}"
    let some (p,e) := prior[← i.getNat?]? | throw s!"forward premise of {name}"
    if p ≠ u then throw s!"wrong premise for {name}"
    d := .app p d e
    goal := v
  let .mem .. := goal | throw s!"missing arguments for {name}"
  return (goal,d)

/-- Expand the trace using just set generalization, introductions,
    specialization, application and hypotheses. -/
def readReceipt (rows : Json) : Except String Proof := do
  let mut prev := #[]
  for line in (← rows.getArr?) do
    prev := prev.push (← readLine prev line)
  let some (_,d) := prev.back? | throw "empty checker receipt"
  return .genS (Nat.repeat Proof.intro Symbolic.names.length d)

private def treeJson : Tree → Json
  | .num n => if n ≤ 255 then toJson n else termJson (numeral n)
  | .pair x y => arr ["pair",treeJson x,treeJson y]

private def treeSize : Tree → Nat
  | .num n => n+1
  | .pair a b => 4 + 3 * treeSize a + 2 * treeSize b

/-- This bound is for printing the explicit Peanis arithmetic tree, not
    for the predicate, its external proof, or the symbolic checker run. -/
def reflectRequest (m : Theory) (p : Form) (d : Proof) (run : Execute.Result) :
    Except String Json := do
  let some root := run.root | throw "no successful run"
  unless root+1 == run.run.entries.size do throw "receipt root is not last"
  let input := request m p d
  let .pair (.pair u q) e := input | throw "invalid input code"
  if treeSize input > 100000 then
    throw "explicit arithmetic query too large for reflect, use self-verify for symbolic replay"
  let mut rows := #[]
  for entry in run.run.entries do
    rows := rows.push (arr [entry.name,.arr (entry.params.map treeJson),toJson entry.deps])
  let goal := arr ["peanispeanis",treeJson u,treeJson q,treeJson e]
  return arr ["aca0",goal,arr ["receipt",.arr rows]]

end Peanis.Protocol

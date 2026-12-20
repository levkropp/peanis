import Peanis.Self.Receipt
import Std.Data.HashMap

/- Untrusted, mode-directed search for receipts. There is no call to check
   or accept here. Each successful step is reconstructed by Progress and
   receipt replay is available separately from the search implementation. -/
namespace Peanis.Self.Execute
set_option genInjectivity false
set_option genSizeOf false

structure Rule where
  address : Address
  name : String
  vars : Nat
  tests : List Atom
  body : List Atom
  result : Atom

private def flatten : Program → List (Address × Clause)
  | .rule c => [(.here,c)]
  | .join a b => (flatten a).map (fun x => (Address.left x.1,x.2)) ++
      (flatten b).map (fun x => (Address.right x.1,x.2))

private def inspect (i : Address) (name : String) (n : Nat) (hs : List Atom) : Clause → Rule
  | .bind c => inspect i name (n+1) hs c
  | .need a c => inspect i name n (a::hs) c
  | .head a =>
    let xs := hs.reverse
    ⟨i,name,n,xs.take n,xs.drop n,a⟩

def rules : Array (Array Rule) := Id.run do
  let mut table := Array.replicate Symbolic.predicates.length #[]
  for ((i,c),name) in (flatten program).zip Symbolic.names do
    let row := inspect i name 0 [] c
    table := table.modify row.result.symbol (·.push row)
  return table

private abbrev Slots := Array (Option Tree)

private def fit (σ : Slots) (p : Code) (x : Tree) : Option Slots := do
  match p with
  | .slot i =>
    match ← σ[i]? with
    | none => return σ.set! i (some x)
    | some t => if t = x then return σ else none
  | .inc p =>
    let .num (n+1) := x | none
    fit σ p (.num n)
  | .lit n => if x = .num n then return σ else none
  | .pair a b =>
    let .pair u v := x | none
    fit (← fit σ a u) b v

private def build (σ : Slots) : Code → Option Tree
  | .slot i => do (← σ[i]?)
  | .lit n => some (.num n)
  | .inc c => do return (← build σ c).bump
  | .pair a b => do return .pair (← build σ a) (← build σ b)

structure Entry where
  name : String
  address : Address
  params : Array Tree
  deps : Array Nat
  answer : Option Tree
  evidence : Progress program seed

structure Run where
  entries : Array Entry := #[]
  cache : Std.HashMap (Nat × Tree) (Option Nat) := {}
  hits : Nat := 0

private abbrev Solve := StateT Run (Except String)
private abbrev Goal := Nat → Tree → Solve (Option Nat)

/-- Verify the particular instantiations and all previously computed premises
    before recording a fact. Even a bug in matching cannot forge this value. -/
private def recordFact (r : Rule) (σ : Slots) (deps : Array Nat) : Solve Nat := do
  let some initial := Progress.start program seed r.address | throw "invalid address"
  let mut h := initial
  let mut actuals := #[]
  for v in σ.reverse do
    let some t := v | throw "undetermined rule variable"
    let some k := h.bind t | throw "invalid instantiation"
    actuals := actuals.push t
    h := k
  let state ← get
  for i in deps do
    let some u := state.entries[i]? | throw "forward dependency"
    let some k := h.use u.evidence | throw "invalid premise"
    h := k
  let .head _ := h.clause | throw "unfinished rule"
  let answer ← match r.result.output with
    | none => pure none
    | some a =>
      let some u := build σ a | throw "undetermined output"
      pure (some u)
  let e := { name := r.name, address := r.address, params := actuals, deps,
             answer, evidence := h : Entry }
  set { state with entries := state.entries.push e }
  return state.entries.size

private def tryRule (solve : Goal) (r : Rule) (input : Tree) : Solve (Option Nat) := do
  let some slots := fit (Array.replicate r.vars none) r.result.input input | return none
  let mut σ := slots
  let mut deps := #[]
  -- Functional outputs bind fresh variables before their sort tests run.
  for a in r.body do
    let some arg := build σ a.input | throw s!"unbound input in {r.name}"
    let some i ← solve a.symbol arg | return none
    if let some pat := a.output then
      let some entry := (← get).entries[i]? | throw "missing dependency"
      let some x := entry.answer | throw "missing output"
      let some τ := fit σ pat x | return none
      σ := τ
    deps := deps.push i
  let mut tests := #[]
  for a in r.tests do
    let some arg := build σ a.input | throw s!"unbound guard in {r.name}"
    let some i ← solve a.symbol arg | return none
    tests := tests.push i
  return some (← recordFact r σ (tests ++ deps))

private partial def solve (id : Nat) (arg : Tree) : Solve (Option Nat) := do
  if let some res := (← get).cache[(id,arg)]? then
    modify (fun s => { s with hits := s.hits+1 })
    return res
  let some candidates := rules[id]? | throw "unknown symbol"
  let mut answer := none
  for r in candidates do
    if let some i ← tryRule solve r arg then
      answer := some i
      break
  modify (fun s => { s with cache := s.cache.insert (id,arg) answer })
  return answer

structure Result where
  run : Run
  root : Option Nat

def Result.accepted (r : Result) := r.root.isSome

def execute (m : Theory) (p : Form) (d : Proof) : Except String Result := do
  let arg := request m p d
  let (res,s) ← (solve question.symbol arg).run {}
  if let some i := res then
    let some e := s.entries[i]? | throw "root is missing"
    unless e.evidence.matchesGoal question.symbol arg do throw "root does not match the input"
  return ⟨s,res⟩

/-- Turn the shared run into a receipt using earlier results by reference. -/
def Result.receipt (r : Result) : Option Receipt := do
  let root ← r.root
  let mut rows := #[]
  for entry in r.run.entries do
    let mut w := Receipt.start entry.address
    for x in entry.params do w := .bind w x
    for i in entry.deps do w := .use w (← rows[i]?)
    rows := rows.push w
  rows[root]?

end Peanis.Self.Execute

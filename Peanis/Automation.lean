import Peanis.Library

/- Automation is outside the trusted kernel. Each successful path produces an
   ordinary Proof using only specialization, equality, implication and induction. -/
namespace Peanis.Auto
set_option genInjectivity false
open Peanis.Protocol

/-- Replace each occurrence of t, including under nested number binders, by
    a fresh hole. Variables outside those binders shift up one position. -/
def abstractTerm (t : Term) (k : Nat) (a : Term) : Term :=
  if a = t then .var k else
  match a with
  | .var i => .var (if i < k then i else i+1)
  | .zero => .zero
  | .succ x => .succ (abstractTerm t k x)
  | .add x y => .add (abstractTerm t k x) (abstractTerm t k y)
  | .mul x y => .mul (abstractTerm t k x) (abstractTerm t k y)

def abstractForm (t : Term) (k : Nat) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (abstractTerm t k a) (abstractTerm t k b)
  | .mem a i => .mem (abstractTerm t k a) i
  | .imp a b => .imp (abstractForm t k a) (abstractForm t k b)
  | .allN a => .allN (abstractForm t.up (k+1) a)
  | .allS a => .allS (abstractForm t k a)

/-- A certificate annotated with endpoints, used only while building a proof. -/
structure Link where
  a : Term
  b : Term
  d : Proof

instance : Inhabited Link := ⟨⟨.zero, .zero, .hole⟩⟩

namespace Link
def refl (a : Term) : Link := ⟨a, a, .law (.refl a)⟩

def sym (e : Link) : Link :=
  ⟨e.b, e.a, .subst (.eq (.var 0) e.a.up) e.a e.b e.d (refl e.a).d⟩

def trans (f g : Link) : Link :=
  if f.a = f.b then g else if g.a = g.b then f else
  ⟨f.a, g.b, .subst (.eq f.a.up (.var 0)) g.a g.b g.d f.d⟩

def congr (t : Term) (e : Link) : Link :=
  let a := t.sub (push e.a Term.var)
  let b := t.sub (push e.b Term.var)
  if a = b then refl a else
    ⟨a, b, .subst (.eq a.up t) e.a e.b e.d (refl a).d⟩

def succ (e : Link) := e.congr (.succ (.var 0))

def binary (op : Term → Term → Term) (f g : Link) :=
  (f.congr (op (.var 0) g.a.up)).trans (g.congr (op f.b.up (.var 0)))

def add := binary Term.add
def mul := binary Term.mul

def law (l : Law) : Link :=
  match l.claim with
  | .eq a b => ⟨a, b, .law l⟩
  | _ => ⟨.zero, .zero, .hole⟩
end Link

abbrev Search := StateT Nat (Except String)

private def tick : Search Unit := do
  let fuel ← get
  if fuel == 0 then throw "automation_budget"
  set (fuel - 1)

private def instanceOf (env : Bindings) (name : String) (ts : List Term) : Search Link := do
  let some q := lookup env name | throw "missing_automation_dependency"
  let some (.eq a b, pr) := specialize q .hyp ts | throw "invalid_automation_dependency"
  return ⟨a, b, pr⟩

private def one := Term.succ .zero

-- Order variables by index and put the unit first. Products and sums are
-- right-associated, with repeated monomials representing natural coefficients.
private def factors : Term → List Nat
  | .var i => [i]
  | .mul (.var i) t => i :: factors t
  | _ => []

private def before (a b : Term) : Bool := decide (factors a < factors b)

private def insertAdd (env : Bindings) (x : Term) (b : Term) : Search Link := do
  tick
  match b with
  | .add y z =>
    if before y x then
      let swap ← instanceOf env "add_left_comm" [x,y,z]
      return swap.trans (.add (.refl y) (← insertAdd env x z))
    return .refl (.add x b)
  | _ =>
    if before b x then instanceOf env "add_comm" [x,b]
    else return .refl (.add x b)

private def addPoly (env : Bindings) (a b : Term) : Search Link := do
  tick
  if b = .zero then return .law (.addZero a)
  match a with
  | .zero => instanceOf env "zero_add" [b]
  | .add x xs =>
    let assoc ← instanceOf env "add_assoc" [x,xs,b]
    let rest ← addPoly env xs b
    return (assoc.trans (.add (.refl x) rest)).trans (← insertAdd env x rest.b)
  | _ => insertAdd env a b

private def insertMul (env : Bindings) (x : Term) (b : Term) : Search Link := do
  tick
  match b with
  | .mul y z =>
    if before y x then
      let assoc ← instanceOf env "mul_assoc" [x,y,z]
      let comm ← instanceOf env "mul_comm" [x,y]
      let reassoc ← instanceOf env "mul_assoc" [y,x,z]
      let swap := (assoc.sym.trans (.mul comm (.refl z))).trans reassoc
      return swap.trans (.mul (.refl y) (← insertMul env x z))
    return .refl (.mul x b)
  | _ =>
    if before b x then instanceOf env "mul_comm" [x,b]
    else return .refl (.mul x b)

private def mulMono (env : Bindings) (a b : Term) : Search Link := do
  tick
  if a = one then return ← instanceOf env "one_mul" [b]
  if b = one then return ← instanceOf env "mul_one" [a]
  match a with
  | .mul x xs =>
    let assoc ← instanceOf env "mul_assoc" [x,xs,b]
    let rest ← mulMono env xs b
    return (assoc.trans (.mul (.refl x) rest)).trans (← insertMul env x rest.b)
  | _ => insertMul env a b

private partial def mulPoly (env : Bindings) (a b : Term) : Search Link := do
  tick
  match a, b with
  | _, .zero => return .law (.mulZero a)
  | .zero, _ => instanceOf env "zero_mul" [b]
  | .add x y, _ =>
    let dist ← instanceOf env "add_mul" [x,y,b]
    let l ← mulPoly env x b
    let r ← mulPoly env y b
    return (dist.trans (.add l r)).trans (← addPoly env l.b r.b)
  | _, .add x y =>
    let dist ← instanceOf env "mul_add" [a,x,y]
    let l ← mulPoly env a x
    let r ← mulPoly env a y
    return (dist.trans (.add l r)).trans (← addPoly env l.b r.b)
  | _, _ => mulMono env a b

private def polynomial (env : Bindings) (t : Term) : Search Link := do
  tick
  match t with
  | .zero | .var _ => return .refl t
  | .succ a =>
    let l ← polynomial env a
    if l.b = .zero then return l.succ
    let addOne := (Link.law (.addSucc l.b .zero)).trans (Link.law (.addZero l.b)).succ
    return (l.succ.trans addOne.sym).trans (← addPoly env l.b one)
  | .add a b =>
    let l ← polynomial env a
    let r ← polynomial env b
    return (l.add r).trans (← addPoly env l.b r.b)
  | .mul a b =>
    let l ← polynomial env a
    let r ← polynomial env b
    return (l.mul r).trans (← mulPoly env l.b r.b)

private def size : Term → Nat
  | .var _ | .zero => 1
  | .succ t => size t + 1
  | .add a b | .mul a b => size a + size b + 1

private def localRule (ctx : List Form) (t : Term) : Option Link := do
  for p in ctx do
    if let .eq a b := p then
      if a = t && size b < size a then return ⟨a,b,.hyp⟩
      if b = t && size a < size b then return (Link.sym ⟨a,b,.hyp⟩)
  none

/-- Evaluate by the primitive recursion equations and decreasing local equations.
    Test hypotheses before unfolding, so an induction hypothesis can fire. -/
private partial def reduce (ctx : List Form) (t : Term) : Search Link := do
  tick
  if let some h := localRule ctx t then return h.trans (← reduce ctx h.b)
  let first ← match t with
    | .zero | .var _ => pure (Link.refl t)
    | .succ a => do pure (← reduce ctx a).succ
    | .add a b => do pure ((← reduce ctx a).add (← reduce ctx b))
    | .mul a b => do pure ((← reduce ctx a).mul (← reduce ctx b))
  if let some h := localRule ctx first.b then return (first.trans h).trans (← reduce ctx h.b)
  let step := match first.b with
    | .add a .zero => some (Link.law (.addZero a))
    | .add a (.succ b) => some (Link.law (.addSucc a b))
    | .mul a .zero => some (Link.law (.mulZero a))
    | .mul a (.succ b) => some (Link.law (.mulSucc a b))
    | _ => none
  if let some e := step then return (first.trans e).trans (← reduce ctx e.b)
  return first

private def proveEq (norm : Term → Search Link) (a b : Term) : Search Proof := do
  let x ← norm a
  let y ← norm b
  if x.b ≠ y.b then throw "different_normal_forms"
  return (x.trans y.sym).d

private def absurdEq (a b : Term) (e : Proof) : Option Proof :=
  match a, b with
  | .succ x, .zero => some (.app (.eq a b) (.law (.nonzero x)) e)
  | .zero, .succ y => some (.app (.eq b a) (.law (.nonzero y)) (Link.sym ⟨a,b,e⟩).d)
  | .succ x, .succ y => absurdEq x y (.app (.eq a b) (.law (.injective x y)) e)
  | _, _ => none

private def contradiction (ctx : List Form) : Search Proof := do
  for q in ctx do
    if let .eq a b := q then
      -- Do not rewrite either endpoint with the very equation being refuted.
      let x ← reduce [] a
      let y ← reduce [] b
      if let some d := absurdEq x.b y.b ((x.sym.trans ⟨a,b,.hyp⟩).trans y).d then return d
  throw "no_contradiction"

private def byInduction (p : Form) (base step : Proof) : Proof :=
  .app (.allN (.imp p p.step)) (.app (p.atN .zero) (.ind p) base) (.genN (.intro step))

private def solve (env : Bindings) (ring : Bool) (ctx : List Form) (goal : Form) :
    Search Proof := do
  tick
  if @decide _ (decHyp goal ctx) then return .hyp
  match goal with
  | .eq a b =>
    if a = b then return .law (.refl a)
    if @decide _ (decHyp (.eq b a) ctx) then return (Link.sym ⟨b,a,.hyp⟩).d
    if ring then proveEq (polynomial env) a b else proveEq (reduce ctx) a b
  | .imp a b => return .intro (← solve env ring (a :: ctx) b)
  | .allN a => return .genN (← solve env ring (ctx.map Form.upN) a)
  | .allS a => return .genS (← solve env ring (ctx.map Form.upS) a)
  | .bot => contradiction ctx
  | .mem .. => throw "no_matching_hypothesis"

def tactic (kind : String) (env : Bindings) (ctx : List Form) (goal : Form) :
    Except String Proof := do
  let direct := (solve env false ctx goal).run' 4096
  if kind == "simp" then return ← direct
  if kind == "auto" then
    if let .ok d := direct then return d
  if kind == "induction" || kind == "auto" then
    if let .allN p := goal then
      if p.arith then
        let inductionProof : Search Proof := do
          let base ← solve env false ctx (p.atN .zero)
          let step ← solve env false (p :: ctx.map Form.upN) p.step
          return byInduction p base step
        let result := inductionProof.run' 4096
        if kind == "induction" then return ← result
        if let .ok d := result then return d
    if kind == "induction" then throw "expected_arithmetical_universal"
  (solve env true ctx goal).run' 4096

end Peanis.Auto

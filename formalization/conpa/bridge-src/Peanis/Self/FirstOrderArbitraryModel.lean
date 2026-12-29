import Peanis.Kernel

/- External satisfaction for arbitrary first-order arithmetic structures.
   This is not an arithmetized truth predicate, nor a proof of consistency
   inside PA. No set interpretation is asserted: non-FO constructors have
   a default false interpretation, used only in the total host recursion. -/
namespace Peanis.Self.FirstOrderModel
set_option genInjectivity false

structure Ops (V : Type) where
  zero : V
  succ : V → V
  add : V → V → V
  mul : V → V → V

def termVal {V : Type} (o : Ops V) (ρ : Nat→V) : Term → V
  | .var i => ρ i
  | .zero => o.zero
  | .succ a => o.succ (termVal o ρ a)
  | .add a b => o.add (termVal o ρ a) (termVal o ρ b)
  | .mul a b => o.mul (termVal o ρ a) (termVal o ρ b)

def truth {V : Type} (o : Ops V) (ρ : Nat→V) : Form → Prop
  | .bot => False
  | .eq a b => termVal o ρ a=termVal o ρ b
  | .mem _ _ => False
  | .imp a b => truth o ρ a→truth o ρ b
  | .allN p => ∀ x:V, truth o (push x ρ) p
  | .allS _ => False

variable {V : Type} (o : Ops V)

theorem termVal_sub (t : Term) (σ : Nat→Term) (ρ δ : Nat→V)
    (h : ∀ i, termVal o ρ (σ i)=δ i) :
    termVal o ρ (t.sub σ)=termVal o δ t := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg o.succ ih
  | add a b ia ib => exact (congr (congrArg o.add ia) ib : o.add _ _ = o.add _ _)
  | mul a b ia ib => exact (congr (congrArg o.mul ia) ib : o.mul _ _ = o.mul _ _)

theorem termVal_up (t : Term) (ρ : Nat→V) (x : V) :
    termVal o (push x ρ) t.up=termVal o ρ t :=
  termVal_sub o t (fun i=>.var (i+1)) _ _ (fun _=>rfl)

theorem truth_sub (p : Form) (σ : Sub) (ρ δ : Nat→V)
    (h : ∀i, termVal o ρ (σ.num i)=δ i) :
    truth o ρ (p.sub σ) ↔ truth o δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | mem _ _ => exact Iff.rfl
  | allS _ ih => exact Iff.rfl
  | eq a b =>
    change (termVal o ρ (a.sub σ.num)=termVal o ρ (b.sub σ.num)) ↔ termVal o δ a=termVal o δ b
    rw [termVal_sub o a σ.num ρ δ h,termVal_sub o b σ.num ρ δ h]
  | imp a b ia ib =>
    constructor
    · exact fun f x => (ib σ ρ δ h).mp (f ((ia σ ρ δ h).mpr x))
    · exact fun f x => (ib σ ρ δ h).mpr (f ((ia σ ρ δ h).mp x))
  | allN p ih =>
    have lift : ∀ x : V, ∀ i, termVal o (push x ρ) (σ.liftN.num i)=push x δ i := by
      intro x i
      cases i with
      | zero => rfl
      | succ i => exact (termVal_up o (σ.num i) ρ x).trans (h i)
    constructor
    · exact fun f x => (ih σ.liftN (push x ρ) (push x δ) (lift x)).mp (f x)
    · exact fun f x => (ih σ.liftN (push x ρ) (push x δ) (lift x)).mpr (f x)

theorem truth_upN (ρ : Nat→V) (x : V) (p : Form) :
    truth o (push x ρ) p.upN ↔ truth o ρ p :=
  truth_sub o p {num:=fun i=>.var (i+1)} _ _ (fun _=>rfl)

theorem truth_atN (ρ : Nat→V) (t : Term) (p : Form) :
    truth o ρ (p.atN t) ↔ truth o (push (termVal o ρ t) ρ) p := by
  apply truth_sub o p {num:=push t Term.var}
  intro i
  cases i <;> rfl

theorem truth_step (ρ : Nat→V) (x : V) (p : Form) :
    truth o (push x ρ) p.step ↔ truth o (push (o.succ x) ρ) p := by
  apply truth_sub o p {num:=push (.succ (.var 0)) (fun i=>.var (i+1))}
  intro i
  cases i <;> rfl

/-- Interpret the exact PA induction schema in an arbitrary structure;
    no induction on V, no assumed standardness. -/
structure PAFOModel {V : Type} (o : Ops V) : Prop where
  injective : ∀ a b, o.succ a=o.succ b→a=b
  nonzero : ∀ a, o.succ a≠o.zero
  addZero : ∀ a, o.add a o.zero=a
  addSucc : ∀ a b, o.add a (o.succ b)=o.succ (o.add a b)
  mulZero : ∀ a, o.mul a o.zero=o.zero
  mulSucc : ∀ a b, o.mul a (o.succ b)=o.add (o.mul a b) a
  induction : ∀ (p : Form), p.firstOrder=true → ∀ ρ : Nat→V,
    truth o (push o.zero ρ) p →
    (∀ x, truth o (push x ρ) p→truth o (push (o.succ x) ρ) p) →
    ∀ x, truth o (push x ρ) p

theorem law_valid (h : PAFOModel o) (ρ : Nat→V) (l : Law) :
    truth o ρ l.claim := by
  cases l with
  | refl t => rfl
  | injective a b => exact h.injective _ _
  | nonzero a => exact h.nonzero _
  | addZero a => exact h.addZero _
  | addSucc a b => exact h.addSucc _ _
  | mulZero a => exact h.mulZero _
  | mulSucc a b => exact h.mulSucc _ _

theorem induction_valid (h : PAFOModel o) (ρ : Nat→V) (p : Form)
    (fo : p.firstOrder=true) : truth o ρ p.inductionAx := by
  intro base step
  exact h.induction p fo ρ ((truth_atN o ρ .zero p).mp base)
    (fun x q=>(truth_step o ρ x p).mp (step x q))

end Peanis.Self.FirstOrderModel

import Peanis.Analysis
import Peanis.Analysis.Integers
import Peanis.Correctness

/- Meaning of the macros for all expressions and environments. Positive
   denominators allow us to state the fraction comparisons entirely in Int
   and Nat. These theorems require neither choice nor excluded middle. -/
namespace Peanis.Analysis
set_option backward.match.sparseCases false

theorem conj_iff (ρ : Env) (a b : Form) :
    Holds ρ (a.conj b) ↔ Holds ρ a ∧ Holds ρ b := by
  constructor
  · intro h
    exact ⟨stable _ _ (fun k => h (fun x _ => k x)),
      stable _ _ (fun k => h (fun _ y => k y))⟩
  · exact fun h k => k h.1 h.2

private theorem lift_eval (ρ : Env) (w : Nat) (a : Term) :
    a.up.eval (ρ.withN w) = a.eval ρ :=
  a.eval_sub (fun i => .var (i+1)) _ _ (fun _ => rfl)

theorem le_iff (ρ : Env) (a b : Term) :
    Holds ρ (le a b) ↔ a.eval ρ ≤ b.eval ρ := by
  change (¬ ∀ w, ¬ (a.up.eval (ρ.withN w) + w = b.up.eval (ρ.withN w))) ↔ _
  constructor
  · intro h
    apply Decidable.byContradiction
    intro k
    apply h
    intro w e
    rw [lift_eval,lift_eval] at e
    exact k (Nat.le.intro e)
  · intro h k
    obtain ⟨w,e⟩ := Nat.le.dest h
    apply k w
    rw [lift_eval,lift_eval]
    exact e

theorem lt_iff (ρ : Env) (a b : Term) :
    Holds ρ (lt a b) ↔ a.eval ρ < b.eval ρ := le_iff ρ a.succ b

namespace Signed
def value (ρ : Env) (x : Signed) : Int :=
  Difference.value (x.pos.eval ρ) (x.neg.eval ρ)

theorem as_sub (ρ : Env) (x : Signed) :
    x.value ρ = (x.pos.eval ρ : Int) - x.neg.eval ρ :=
  Difference.as_sub _ _

theorem flip_value (ρ : Env) (x : Signed) : x.flip.value ρ = -x.value ρ :=
  Difference.flip _ _

theorem add_value (ρ : Env) (x y : Signed) :
    (x.add y).value ρ = x.value ρ + y.value ρ :=
  Difference.add (x.pos.eval ρ) (x.neg.eval ρ) (y.pos.eval ρ) (y.neg.eval ρ)

theorem mul_value (ρ : Env) (x y : Signed) :
    (x.mul y).value ρ = x.value ρ * y.value ρ :=
  Difference.mul (x.pos.eval ρ) (x.neg.eval ρ) (y.pos.eval ρ) (y.neg.eval ρ)

theorem scale_value (ρ : Env) (x : Signed) (t : Term) :
    (x.scale t).value ρ = x.value ρ * t.eval ρ :=
  Difference.scale (t.eval ρ) (x.pos.eval ρ) (x.neg.eval ρ)

theorem within_iff (ρ : Env) (x : Signed) (r : Term) :
    Holds ρ (x.within r) ↔ (x.value ρ).natAbs ≤ r.eval ρ :=
  (conj_iff ρ _ _).trans ((and_congr (le_iff ρ _ _) (le_iff ρ _ _)).trans
    (Difference.abs_le (r.eval ρ) (x.pos.eval ρ) (x.neg.eval ρ)).symm)
end Signed

namespace RatExpr
def cross (ρ : Env) (x y : RatExpr) : Int := x.num.value ρ * y.den.eval ρ

/-- |X/Y - U/V| ≤ r/(k+1), after multiplying by the positive Y V (k+1). -/
def bound (ρ : Env) (x y : RatExpr) (r k : Nat) : Prop :=
  (x.cross ρ y - y.cross ρ x).natAbs * (k+1) ≤ (x.den.eval ρ * y.den.eval ρ) * r

theorem add_value (ρ : Env) (x y : RatExpr) :
    (x.add y).num.value ρ = x.cross ρ y + y.cross ρ x := by
  unfold add
  rw [Signed.add_value,Signed.scale_value,Signed.scale_value]
  rfl

theorem mul_value (ρ : Env) (x y : RatExpr) :
    (x.mul y).num.value ρ = x.num.value ρ * y.num.value ρ :=
  Signed.mul_value ρ x.num y.num

theorem scale_value (ρ : Env) (x : RatExpr) (n d : Term) :
    (x.scale n d).num.value ρ = x.num.value ρ * n.eval ρ :=
  Signed.scale_value ρ x.num n

theorem denominators (ρ : Env) (x y : RatExpr) (n d : Term) :
    (x.add y).den.eval ρ = x.den.eval ρ * y.den.eval ρ ∧
    (x.mul y).den.eval ρ = x.den.eval ρ * y.den.eval ρ ∧
    (x.scale n d).den.eval ρ = x.den.eval ρ * (d.eval ρ + 1) ∧
    x.flip.den.eval ρ = x.den.eval ρ := ⟨rfl,rfl,rfl,rfl⟩

theorem sub_value (ρ : Env) (x y : RatExpr) :
    (x.add y.flip).num.value ρ = x.cross ρ y - y.cross ρ x := by
  change ((x.num.scale y.den).add (y.num.scale x.den).flip).value ρ = _
  rw [Signed.add_value,Signed.flip_value,Signed.scale_value,Signed.scale_value]
  rfl

theorem eq_iff (ρ : Env) (x y : RatExpr) :
    Holds ρ (x.eq y) ↔ x.cross ρ y = y.cross ρ x := by
  unfold cross
  rw [← Signed.scale_value,← Signed.scale_value]
  let a := x.num.scale y.den
  let b := y.num.scale x.den
  exact (Difference.eq (a.pos.eval ρ) (a.neg.eval ρ) (b.pos.eval ρ) (b.neg.eval ρ)).symm

theorem ordered_iff (ρ : Env) (x y : RatExpr) :
    Holds ρ (x.ordered y) ↔ x.cross ρ y ≤ y.cross ρ x := by
  unfold cross
  rw [← Signed.scale_value,← Signed.scale_value]
  let a := x.num.scale y.den
  let b := y.num.scale x.den
  exact (le_iff ρ _ _).trans
    (Difference.le (a.pos.eval ρ) (a.neg.eval ρ) (b.pos.eval ρ) (b.neg.eval ρ)).symm

theorem near_iff (ρ : Env) (x y : RatExpr) (r k : Term) :
    Holds ρ (x.near y r k) ↔ x.bound ρ y (r.eval ρ) (k.eval ρ) := by
  let z := x.add y.flip
  refine (Signed.within_iff ρ (z.num.scale k.succ) (.mul z.den r)).trans ?_
  unfold z
  rw [Signed.scale_value,sub_value,Difference.abs_scale]
  exact Iff.rfl

theorem certified {m : Theory} {d : Proof} {x y : RatExpr} {r k : Term}
    (ok : accept m (x.near y r k) d) (ρ : Env) :
    x.bound ρ y (r.eval ρ) (k.eval ρ) :=
  (near_iff ρ _ _ _ _).mp (accept_sound ok ρ)
end RatExpr

namespace ComplexExpr
theorem add_value (ρ : Env) (x y : ComplexExpr) :
    (x.add y).re.value ρ = x.real.cross ρ y.real + y.real.cross ρ x.real ∧
    (x.add y).im.value ρ = x.imag.cross ρ y.imag + y.imag.cross ρ x.imag :=
  ⟨x.real.add_value ρ y.real, x.imag.add_value ρ y.imag⟩

theorem scale_value (ρ : Env) (x : ComplexExpr) (n d : Term) :
    (x.scale n d).re.value ρ = x.re.value ρ * n.eval ρ ∧
    (x.scale n d).im.value ρ = x.im.value ρ * n.eval ρ :=
  ⟨x.re.scale_value ρ n, x.im.scale_value ρ n⟩

theorem denominators (ρ : Env) (x y : ComplexExpr) (n d : Term) :
    (x.add y).den.eval ρ = x.den.eval ρ * y.den.eval ρ ∧
    (x.mul y).den.eval ρ = x.den.eval ρ * y.den.eval ρ ∧
    (x.scale n d).den.eval ρ = x.den.eval ρ * (d.eval ρ + 1) := ⟨rfl,rfl,rfl⟩

theorem mul_value (ρ : Env) (x y : ComplexExpr) :
    (x.mul y).re.value ρ = x.re.value ρ * y.re.value ρ - x.im.value ρ * y.im.value ρ ∧
    (x.mul y).im.value ρ = x.re.value ρ * y.im.value ρ + x.im.value ρ * y.re.value ρ := by
  unfold mul
  constructor
  · rw [Signed.add_value,Signed.flip_value,Signed.mul_value,Signed.mul_value]
    rfl
  · rw [Signed.add_value,Signed.mul_value,Signed.mul_value]

theorem eq_iff (ρ : Env) (x y : ComplexExpr) :
    Holds ρ (x.eq y) ↔
      x.real.cross ρ y.real = y.real.cross ρ x.real ∧
      x.imag.cross ρ y.imag = y.imag.cross ρ x.imag :=
  (conj_iff ρ _ _).trans
    (and_congr (RatExpr.eq_iff ρ x.real y.real) (RatExpr.eq_iff ρ x.imag y.imag))

theorem near_iff (ρ : Env) (x y : ComplexExpr) (r k : Term) :
    Holds ρ (x.near y r k) ↔
      x.real.bound ρ y.real (r.eval ρ) (k.eval ρ) ∧
      x.imag.bound ρ y.imag (r.eval ρ) (k.eval ρ) :=
  (conj_iff ρ _ _).trans (and_congr
    (RatExpr.near_iff ρ x.real y.real r k) (RatExpr.near_iff ρ x.imag y.imag r k))

theorem certified {m : Theory} {d : Proof} {x y : ComplexExpr} {r k : Term}
    (ok : accept m (x.near y r k) d) (ρ : Env) :
    x.real.bound ρ y.real (r.eval ρ) (k.eval ρ) ∧
    x.imag.bound ρ y.imag (r.eval ρ) (k.eval ρ) :=
  (near_iff ρ _ _ _ _).mp (accept_sound ok ρ)
end ComplexExpr
end Peanis.Analysis

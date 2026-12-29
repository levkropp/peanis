import Foundation.FirstOrder.Arithmetic.Definability.Hierarchy

namespace PeanisBridge.TraceBounds
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- In every (including nonstandard) model of PA-minus, the additive
    witness used by the Peanis trace formula's order test is bounded. -/
theorem addWitnessBound (x y : V) : (∃ d, x+d=y) ↔ ∃ d < y+1, x+d=y := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, le_iff_lt_succ.mp le_add_self, rfl⟩
  · rintro ⟨d, _, h⟩; exact ⟨d,h⟩

theorem addWitnessLE (x y : V) : (∃ d, x+d=y) ↔ x≤y := by
  rw [le_iff_exists_add]; exact ⟨fun ⟨d,h⟩=>⟨d,h.symm⟩,fun ⟨d,h⟩=>⟨d,h.symm⟩⟩

theorem succWitnessLT (x y : V) : (∃ d, (x+1)+d=y) ↔ x<y := by
  rw [addWitnessLE]; exact succ_le_iff_lt

/-- Both the remainder cell and quotient witness are bounded by the
    coded table's first beta parameter, even if i,b are nonstandard. -/
theorem betaBounds (a b i v : V) :
    (v < 1+(i+1)*b ∧ ∃ q, a=q*(1+(i+1)*b)+v) ↔
    (v < a+1 ∧ v < 1+(i+1)*b ∧ ∃ q < a+1, a=q*(1+(i+1)*b)+v) := by
  constructor
  · rintro ⟨h, q, hq⟩
    have vb : v≤a := by rw [hq]; exact le_add_self
    have qb : q≤a := by
      rw [hq, mul_add, mul_one]
      exact le_trans le_self_add le_self_add
    exact ⟨le_iff_lt_succ.mp vb,h,q,le_iff_lt_succ.mp qb,hq⟩
  · rintro ⟨_,h,q,_,hq⟩; exact ⟨h,q,hq⟩

theorem cellWitnessBound (a b i : V) (P : V→Prop) :
    (∃ v, (v < 1+(i+1)*b ∧ ∃ q, a=q*(1+(i+1)*b)+v) ∧ P v) ↔
    (∃ v < a+1, (v < 1+(i+1)*b ∧ ∃ q < a+1, a=q*(1+(i+1)*b)+v) ∧ P v) := by
  constructor
  · rintro ⟨v,h,Pv⟩
    obtain ⟨hv,hmod,hq⟩ := (betaBounds a b i v).mp h
    exact ⟨v,hv,⟨hmod,hq⟩,Pv⟩
  · rintro ⟨v,hv,⟨hmod,hq⟩,Pv⟩
    exact ⟨v,(betaBounds a b i v).mpr ⟨hv,hmod,hq⟩,Pv⟩

theorem rowWitnessBound (k : V) (P : V→Prop) :
    (∀ i, (∃ d, (i+1)+d=k+1) → P i) ↔ ∀ i < k+1, P i := by
  simp only [succWitnessLT]

end PeanisBridge.TraceBounds
#print axioms PeanisBridge.TraceBounds.addWitnessBound
#print axioms PeanisBridge.TraceBounds.addWitnessLE
#print axioms PeanisBridge.TraceBounds.succWitnessLT
#print axioms PeanisBridge.TraceBounds.betaBounds
#print axioms PeanisBridge.TraceBounds.cellWitnessBound
#print axioms PeanisBridge.TraceBounds.rowWitnessBound

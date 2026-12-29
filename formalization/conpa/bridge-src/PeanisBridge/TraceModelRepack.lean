import PeanisBridge.TraceModelCRT
import Foundation.FirstOrder.Arithmetic.IOpen.Basic

namespace PeanisBridge.TraceModelRepack
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelCRT PeanisBridge.TraceModelRelation
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def betaRead (a b i : V) : V := a % modulus b i

theorem modulusPos (b i : V) : 0<modulus b i := by unfold modulus; simp

theorem betaRead_graph (a b i v : V) : betaRel a b i v ↔ betaRead a b i=v := by
  constructor
  · rintro ⟨hr,q,hq⟩
    unfold betaRead
    change v < modulus b i at hr
    change a=q*modulus b i+v at hq
    rw [hq]; exact Arithmetic.mod_mul_add_of_lt q (modulus b i) hr
  · intro e; subst v
    refine ⟨Arithmetic.mod_lt a (modulusPos b i),a/modulus b i,?_⟩
    have h := Arithmetic.div_add_mod a (modulus b i)
    change a=(a/modulus b i)*modulus b i+a%modulus b i
    rw [mul_comm (a/modulus b i)]; exact h.symm

instance betaReadDefinable (a b : V) : 𝚺ᴬ₁-Function₁ (betaRead a b) := by
  unfold betaRead modulus
  definability

theorem betaPackRead (g : V→V) (hg : 𝚺ᴬ₁-Function₁ g) (N : V) :
    ∃ a b, ∀ i < N, betaRead a b i=g i := by
  obtain ⟨a,b,h⟩:=betaPack g hg N
  exact ⟨a,b,fun i hi => (betaRead_graph a b i (g i)).mp (h i hi)⟩

/-- Repack an arbitrary nonstandard finite prefix, then append an arbitrary
    internally definable finite segment. No bound on the replacement coding
    parameters is assumed. -/
theorem repackExtend (a b N M : V) (g : V→V) (hg : 𝚺ᴬ₁-Function₁ g) :
    ∃ a' b', (∀ i < N, betaRead a' b' i=betaRead a b i) ∧ (∀ j < M, betaRead a' b' (N+j)=g j) := by
  classical
  let c : V→V := fun i=>if i<N then betaRead a b i else g (i-N)
  have hc : 𝚺ᴬ₁-Function₁ c := by
    change 𝚺ᴬ₁.Definable (fun v : Fin 2→V => v 0=c (v 1))
    apply Bounding.HierarchySymbol.Definable.of_iff (Q:=fun v : Fin 2→V =>
      (v 1<N ∧ v 0=betaRead a b (v 1)) ∨ (N≤v 1 ∧ v 0=g (v 1-N)))
    · definability
    · intro v; by_cases h : v 1<N
      · simp [c,h,not_le_of_gt h]
      · simp [c,h,le_of_not_gt h]
  obtain ⟨a',b',h⟩ := betaPackRead c hc (N+M)
  refine ⟨a',b',?_,?_⟩
  · intro i hi
    have he := h i (lt_of_lt_of_le hi le_self_add)
    simpa [c,hi] using he
  · intro j hj
    have he := h (N+j) (by simpa using add_lt_add_left hj N)
    have hnot : ¬N+j<N := not_lt_of_ge le_self_add
    simpa [c,hnot] using he

/-- A single appended cell is the model-uniform special case needed by the
    finite trace row assembler. -/
theorem repackAppend (a b N v : V) :
    ∃ a' b', (∀ i < N, betaRead a' b' i=betaRead a b i) ∧ betaRead a' b' N=v := by
  obtain ⟨a', b', h, ht⟩ := repackExtend a b N 1 (fun _=>v) (by definability)
  exact ⟨a',b',h,by simpa using ht 0 Arithmetic.zero_lt_one⟩

end PeanisBridge.TraceModelRepack

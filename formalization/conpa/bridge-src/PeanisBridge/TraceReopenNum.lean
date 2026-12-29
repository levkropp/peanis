import PeanisBridge.TracePlusInduction
import PeanisBridge.TraceStepMapAgreement
namespace PeanisBridge.TraceReopenNum
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.InverseTermCode PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def atVarS (k : V) : V := iterS (forkV 2 (vCode 0)) k

theorem templateSortAt (k : V) : HasAtom 7 (templateS k) := iterSort (liftSort upSort) k

theorem atVarSortAt (k : V) : HasAtom 7 (atVarS k) := iterSort (atSort (hasVar 0)) k

theorem atVarNum (k z : V) : (z≤k → Num (atVarS k) z (vCode z)) ∧ (k≤z → Num (atVarS k) (z+1) (vCode z)) := by
  let B := z+1
  suffices h : ∀ i<B, (i≤k → Num (atVarS k) i (vCode i)) ∧ (k≤i → Num (atVarS k) (i+1) (vCode i)) by exact h z (lt_add_one z)
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold atVarS vCode Num forkV; definability
  | zero =>
    intro i hi
    have ht : HasAtom (2:V) (vCode 0) := hasVar 0
    constructor
    · intro h; have he : i=0 := by simpa using h
      subst i; simpa [atVarS] using numAtZero ht
    · intro _; simpa [atVarS,vCode] using numAtSucc ht i
  | succ k ih =>
    intro i hi
    have hsort := atVarSortAt k
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · constructor
      · intro _; simpa [atVarS,vCode] using numLiftZero hsort
      · intro h; exact False.elim ((not_lt_of_ge h) (by simp : (0:V)<k+1))
    · have hj : j<B := lt_trans (lt_add_one j) hi
      constructor
      · intro h; have he : j≤k := by simpa using h
        simpa [atVarS,vCode] using liftVar hsort ((ih j hj).1 he)
      · intro h; have he : k≤j := by simpa using h
        simpa [atVarS,vCode] using liftVar hsort ((ih j hj).2 he)

theorem reopenNum (k z : V) : ∃ w : V, Num (templateS k) z (vCode w) ∧ Num (atVarS k) w (vCode z) := by
  rcases le_or_gt z k with h | h
  · exact ⟨z,(templateNum k z).1 h,(atVarNum k z).1 h⟩
  · exact ⟨z+1,(templateNum k z).2 h,(atVarNum k z).2 (le_of_lt h)⟩
end PeanisBridge.TraceReopenNum

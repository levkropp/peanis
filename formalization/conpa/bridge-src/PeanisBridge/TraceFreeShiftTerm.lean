import PeanisBridge.TraceStepTermAgreement
namespace PeanisBridge.TraceFreeShiftTerm
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem freeShiftNum (n z : V) : (z<n → Num (iterS 0 n) z (vCode z)) ∧ (n≤z → Num (iterS 0 n) z (vCode (z+1))) := by
  let B := z+1
  suffices h : ∀ i<B, (i<n → Num (iterS 0 n) i (vCode i)) ∧ (n≤i → Num (iterS 0 n) i (vCode (i+1))) by exact h z (lt_add_one z)
  induction n using ISigma1.sigma1_succ_induction with
  | hP => unfold vCode Num forkV; definability
  | zero =>
    intro i hi; constructor
    · intro h; exact False.elim (not_lt_zero h)
    · intro _; simpa [vCode] using numUp i
  | succ n ih =>
    intro i hi
    have hs := iterSort (V:=V) upSort n
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · exact ⟨fun _=>by simpa [vCode] using numLiftZero hs,fun h=>False.elim (not_lt_of_ge h (by simp : (0:V)<n+1))⟩
    · have hj : j<B := lt_trans (lt_add_one j) hi
      constructor
      · intro h; have he : j<n := by simpa using h
        simpa using liftVar hs ((ih j hj).1 he)
      · intro h; have he : n≤j := by simpa using h
        simpa using liftVar hs ((ih j hj).2 he)

/-- Numerical free-variable shift at every internal bound depth. -/
theorem freeShiftTerm (n t : V) (ht : IsSemiterm ℒₒᵣ n t) :
    SubT (iterS 0 n) (sigmaTermCode n t) (sigmaTermCode n (termShift ℒₒᵣ t)) := by
  have hs := iterSort (V:=V) upSort n
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    rw [termShift_bvar,sigmaTermCode_bvar]
    exact subVarTrace hs (hasVar z) ((freeShiftNum n z).1 hz)
  | fvar x =>
    rw [termShift_fvar,sigmaTermCode_fvar,sigmaTermCode_fvar,←add_assoc]
    exact subVarTrace hs (hasVar (n+x+1)) ((freeShiftNum n (n+x)).2 le_self_add)
  | func k f v hf hv ih =>
    rcases isFunc_iff_LOR.mp hf with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termShift_func hf hv.isUTerm,termShiftVec_nil]
      change SubT (iterS 0 n) (sigmaTermCode n (^func 0 (zeroIndex:V) 0)) (sigmaTermCode n (^func 0 (zeroIndex:V) 0))
      rw [←qqZero_eq_qqFunc,sigmaTermCode_zero]
      exact subZeroTrace hs
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termShift_func hf hv.isUTerm,termShiftVec_nil]
      change SubT (iterS 0 n) (sigmaTermCode n (^func 0 (oneIndex:V) 0)) (sigmaTermCode n (^func 0 (oneIndex:V) 0))
      rw [←qqOne_eq_qqFunc,sigmaTermCode_one]
      exact subSuccTrace hs hasZero hasZero (subZeroTrace hs)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha := hv.nth (by norm_num : (0:V)<2)
      have hb := hv.nth (by norm_num : (1:V)<2)
      have ha' : IsSemiterm ℒₒᵣ n a := by simpa using ha
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hb
      rw [termShift_func hf hv.isUTerm,termShiftVec_cons₂ ha'.isUTerm hb'.isUTerm]
      change SubT (iterS 0 n) (sigmaTermCode n (a ^+ b)) (sigmaTermCode n (termShift ℒₒᵣ a ^+ termShift ℒₒᵣ b))
      rw [sigmaTermCode_add ha'.isUTerm hb'.isUTerm,sigmaTermCode_add ha'.isUTerm.termShift hb'.isUTerm.termShift]
      exact subAddTrace hs (hasTermTrace n _ ha'.isUTerm) (hasTermTrace n _ hb'.isUTerm) (hasTermTrace n _ ha'.isUTerm.termShift) (hasTermTrace n _ hb'.isUTerm.termShift)
        (by simpa using ih 0 (by norm_num : (0:V)<2)) (by simpa using ih 1 (by norm_num : (1:V)<2))
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha' : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termShift_func hf hv.isUTerm,termShiftVec_cons₂ ha'.isUTerm hb'.isUTerm]
      change SubT (iterS 0 n) (sigmaTermCode n (a ^* b)) (sigmaTermCode n (termShift ℒₒᵣ a ^* termShift ℒₒᵣ b))
      rw [sigmaTermCode_mul ha'.isUTerm hb'.isUTerm,sigmaTermCode_mul ha'.isUTerm.termShift hb'.isUTerm.termShift]
      exact subMulTrace hs (hasTermTrace n _ ha'.isUTerm) (hasTermTrace n _ hb'.isUTerm) (hasTermTrace n _ ha'.isUTerm.termShift) (hasTermTrace n _ hb'.isUTerm.termShift)
        (by simpa using ih 0 (by norm_num : (0:V)<2)) (by simpa using ih 1 (by norm_num : (1:V)<2))
end PeanisBridge.TraceFreeShiftTerm

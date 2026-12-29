import PeanisBridge.TraceClosureShiftTerm
namespace PeanisBridge.TraceClosureShiftTermTrace
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement PeanisBridge.InverseTermCode PeanisBridge.TraceClosureShiftNum PeanisBridge.TraceClosureShiftTerm
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The actual checker witnesses for one universal-specialization step in
the staged translation of an arbitrary internal arithmetic term. -/
theorem closureStageTerm (k n t : V) (ht : IsSemiterm ℒₒᵣ n t) :
    SubT (atShiftS (k+1) (n+k)) (sigmaTermCode n (termStage (k+1) t))
      (sigmaTermCode n (termStage k t)) := by
  have hs := atShiftSort (k+1) (n+k)
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => unfold atShiftS; definability
  | bvar z hz =>
    rw [termStage_bvar,termStage_bvar,sigmaTermCode_bvar]
    exact subVarTrace hs (hasVar z) (closureBoundNum n k z hz)
  | fvar x =>
    rw [termStage_fvar,termStage_fvar,sigmaTermCode_fvar,sigmaTermCode_fvar]
    exact subVarTrace hs (hasVar (n+closureIndex k x)) (closureStageNum n k x)
  | func l f v hf hv ih =>
    rcases isFunc_iff_LOR.mp hf with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termStage_func hf hv.isUTerm,termStage_func hf hv.isUTerm,termStageVec_nil,termStageVec_nil]
      change SubT (atShiftS (k+1) (n+k)) (sigmaTermCode n (^func 0 (zeroIndex:V) 0)) (sigmaTermCode n (^func 0 (zeroIndex:V) 0))
      rw [←qqZero_eq_qqFunc,sigmaTermCode_zero]
      exact subZeroTrace hs
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termStage_func hf hv.isUTerm,termStage_func hf hv.isUTerm,termStageVec_nil,termStageVec_nil]
      change SubT (atShiftS (k+1) (n+k)) (sigmaTermCode n (^func 0 (oneIndex:V) 0)) (sigmaTermCode n (^func 0 (oneIndex:V) 0))
      rw [←qqOne_eq_qqFunc,sigmaTermCode_one]
      exact subSuccTrace hs hasZero hasZero (subZeroTrace hs)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termStage_func hf hv.isUTerm,termStage_func hf hv.isUTerm,termStageVec_cons₂ ha.isUTerm hb.isUTerm,termStageVec_cons₂ ha.isUTerm hb.isUTerm]
      change SubT (atShiftS (k+1) (n+k)) (sigmaTermCode n (termStage (k+1) a ^+ termStage (k+1) b)) (sigmaTermCode n (termStage k a ^+ termStage k b))
      have ha1 := (termStageSemiterm (k+1) ha).isUTerm
      have hb1 := (termStageSemiterm (k+1) hb).isUTerm
      have ha0 := (termStageSemiterm k ha).isUTerm
      have hb0 := (termStageSemiterm k hb).isUTerm
      rw [sigmaTermCode_add ha1 hb1,sigmaTermCode_add ha0 hb0]
      exact subAddTrace hs (hasTermTrace n _ ha1) (hasTermTrace n _ hb1) (hasTermTrace n _ ha0) (hasTermTrace n _ hb0)
        (by simpa using ih 0 (by norm_num : (0:V)<2)) (by simpa using ih 1 (by norm_num : (1:V)<2))
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termStage_func hf hv.isUTerm,termStage_func hf hv.isUTerm,termStageVec_cons₂ ha.isUTerm hb.isUTerm,termStageVec_cons₂ ha.isUTerm hb.isUTerm]
      change SubT (atShiftS (k+1) (n+k)) (sigmaTermCode n (termStage (k+1) a ^* termStage (k+1) b)) (sigmaTermCode n (termStage k a ^* termStage k b))
      have ha1 := (termStageSemiterm (k+1) ha).isUTerm
      have hb1 := (termStageSemiterm (k+1) hb).isUTerm
      have ha0 := (termStageSemiterm k ha).isUTerm
      have hb0 := (termStageSemiterm k hb).isUTerm
      rw [sigmaTermCode_mul ha1 hb1,sigmaTermCode_mul ha0 hb0]
      exact subMulTrace hs (hasTermTrace n _ ha1) (hasTermTrace n _ hb1) (hasTermTrace n _ ha0) (hasTermTrace n _ hb0)
        (by simpa using ih 0 (by norm_num : (0:V)<2)) (by simpa using ih 1 (by norm_num : (1:V)<2))
theorem termStageBShift (m : V) {n t : V} (ht : IsSemiterm ℒₒᵣ n t) :
    termBShift ℒₒᵣ (termStage m t) = termStage m (termBShift ℒₒᵣ t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | func l f v hf hv ih =>
    have hv' := (termStageSemitermVec m hv).isUTerm
    rw [termStage_func hf hv.isUTerm,termBShift_func hf hv',
      termBShift_func hf hv.isUTerm,termStage_func hf hv.termBShiftVec.isUTerm]
    simp only [qqFunc_inj,true_and]
    apply nth_ext' l (by simp [hv']) (by simp [hv.termBShiftVec.isUTerm])
    intro i hi
    rw [nth_termBShiftVec hv' hi,termStageVec_nth hv.isUTerm hi,
      termStageVec_nth hv.termBShiftVec.isUTerm hi,nth_termBShiftVec hv.isUTerm hi,ih i hi]
  | _ => simp_all

end PeanisBridge.TraceClosureShiftTermTrace


import PeanisBridge.TraceStepMapAgreement
namespace PeanisBridge.TraceStepTermAgreement
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceBoundedTermMap PeanisBridge.TraceStepTemplate PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def templateW (k : V) : V := iterW ?[(^#(0:V))] k

theorem templateWWell (k : V) : IsSemitermVec ℒₒᵣ (1+k) (2+k) (templateW k) := (iterBoundedMap (templateBoundedMap 0) k).2.1

theorem templateWIndex (k : V) : ∀ z<1+k, (templateW k).[z] = ^#z := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold templateW; definability
  | zero =>
    intro z hz; have he : z=0 := by simpa [lt_one_iff_eq_zero] using hz
    subst z; simp [templateW]
  | succ k ih =>
    intro z hz
    rcases zero_or_succ z with rfl | ⟨i,rfl⟩
    · simp [templateW,qVec]
    · have hi : i<1+k := by rw [←add_assoc] at hz; simpa using hz
      rw [templateW,iterW_succ]
      have hw := templateWWell k
      have he : (qVec ℒₒᵣ (templateW k)).[i+1] = termBShift ℒₒᵣ ((templateW k).[i]) := by
        simp [qVec,hw.lh,nth_termBShiftVec hw.isUTerm hi]
      change (qVec ℒₒᵣ (templateW k)).[i+1] = ^#(i+1)
      rw [he,ih i hi,termBShift_bvar]

theorem stepSortAt (k : V) : HasAtom 7 (stepS k) := iterSort stepSort k

theorem atSuccSortAt (k : V) : HasAtom 7 (atSuccS k) := iterSort (atSort (hasSucc (hasVar 0))) k

theorem stepTermAgreement (k t : V) (ht : IsSemiterm ℒₒᵣ (1+k) t) :
    ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) t) y ∧
      SubT (atSuccS k) (sigmaTermCode (2+k) (termSubst ℒₒᵣ (templateW k) t)) y := by
  have hs := stepSortAt k
  have hsa := atSuccSortAt k
  have hw := templateWWell k
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    rw [sigmaTermCode_bvar,termSubst_bvar,templateWIndex k z hz,sigmaTermCode_bvar]
    have hle : z≤k := by
      have e : 1+k=k+1 := by ac_rfl
      rwa [e,lt_succ_iff_le] at hz
    rcases lt_or_eq_of_le hle with h | h
    · have hterm : HasAtom 2 (vCode z) := hasVar z
      exact ⟨vCode z,hterm,subVarTrace hs hterm ((stepNum k z).2 (ne_of_lt h)),subVarTrace hsa hterm ((atSuccNum k z).1 h)⟩
    · have hterm : HasAtom 2 (succTerm (vCode z)) := hasSucc (hasVar z)
      exact ⟨succTerm (vCode z),hterm,subVarTrace hs hterm ((stepNum k z).1 h),subVarTrace hsa hterm ((atSuccNum k z).2.1 h)⟩
  | fvar x =>
    rw [sigmaTermCode_fvar,termSubst_fvar,sigmaTermCode_fvar]
    let z := 1+k+x
    have hz : k<z := by unfold z; rw [show 1+k+x=k+x+1 by ac_rfl]; exact lt_succ_iff_le.mpr le_self_add
    have hz' : 2+k+x=z+1 := by unfold z; rw [←one_add_one_eq_two]; ac_rfl
    rw [hz']
    have hterm : HasAtom 2 (vCode z) := hasVar z
    exact ⟨vCode z,hterm,subVarTrace hs hterm ((stepNum k z).2 (ne_of_gt hz)),subVarTrace hsa hterm ((atSuccNum k z).2.2 (le_of_lt hz))⟩
  | func c f v hF hv ih =>
    rcases isFunc_iff_LOR.mp hF with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termSubst_func hF hv.isUTerm,termSubstVec_nil]
      change ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) (^func 0 (zeroIndex:V) 0)) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (^func 0 (zeroIndex:V) 0)) y
      rw [←qqZero_eq_qqFunc,sigmaTermCode_zero,sigmaTermCode_zero]
      exact ⟨zCode,hasZero,subZeroTrace hs,subZeroTrace hsa⟩
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termSubst_func hF hv.isUTerm,termSubstVec_nil]
      change ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) (^func 0 (oneIndex:V) 0)) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (^func 0 (oneIndex:V) 0)) y
      rw [←qqOne_eq_qqFunc,sigmaTermCode_one,sigmaTermCode_one]
      exact ⟨oneCode,hasSucc hasZero,subSuccTrace hs hasZero hasZero (subZeroTrace hs),subSuccTrace hsa hasZero hasZero (subZeroTrace hsa)⟩
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha : IsSemiterm ℒₒᵣ (1+k) a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb : IsSemiterm ℒₒᵣ (1+k) b := by simpa using hv.nth (by norm_num : (1:V)<2)
      obtain ⟨a',hsa',hA,hA'⟩ := (by simpa using ih 0 (by norm_num : (0:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) a) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (termSubst ℒₒᵣ (templateW k) a)) y)
      obtain ⟨b',hsb',hB,hB'⟩ := (by simpa using ih 1 (by norm_num : (1:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) b) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (termSubst ℒₒᵣ (templateW k) b)) y)
      rw [termSubst_func hF hv.isUTerm,termSubstVec_cons₂ ha.isUTerm hb.isUTerm]
      change ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) (a ^+ b)) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (termSubst ℒₒᵣ (templateW k) a ^+ termSubst ℒₒᵣ (templateW k) b)) y
      rw [sigmaTermCode_add ha.isUTerm hb.isUTerm,sigmaTermCode_add (hw.termSubst ha).isUTerm (hw.termSubst hb).isUTerm]
      exact ⟨addTerm a' b',hasAdd hsa' hsb',subAddTrace hs (hasTermTrace _ _ ha.isUTerm) (hasTermTrace _ _ hb.isUTerm) hsa' hsb' hA hB,
        subAddTrace hsa (hasTermTrace _ _ (hw.termSubst ha).isUTerm) (hasTermTrace _ _ (hw.termSubst hb).isUTerm) hsa' hsb' hA' hB'⟩
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha : IsSemiterm ℒₒᵣ (1+k) a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb : IsSemiterm ℒₒᵣ (1+k) b := by simpa using hv.nth (by norm_num : (1:V)<2)
      obtain ⟨a',hsa',hA,hA'⟩ := (by simpa using ih 0 (by norm_num : (0:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) a) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (termSubst ℒₒᵣ (templateW k) a)) y)
      obtain ⟨b',hsb',hB,hB'⟩ := (by simpa using ih 1 (by norm_num : (1:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) b) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (termSubst ℒₒᵣ (templateW k) b)) y)
      rw [termSubst_func hF hv.isUTerm,termSubstVec_cons₂ ha.isUTerm hb.isUTerm]
      change ∃ y : V, HasAtom 2 y ∧ SubT (stepS k) (sigmaTermCode (1+k) (a ^* b)) y ∧ SubT (atSuccS k) (sigmaTermCode (2+k) (termSubst ℒₒᵣ (templateW k) a ^* termSubst ℒₒᵣ (templateW k) b)) y
      rw [sigmaTermCode_mul ha.isUTerm hb.isUTerm,sigmaTermCode_mul (hw.termSubst ha).isUTerm (hw.termSubst hb).isUTerm]
      exact ⟨forkV 4 (forkV a' b'),hasMul hsa' hsb',subMulTrace hs (hasTermTrace _ _ ha.isUTerm) (hasTermTrace _ _ hb.isUTerm) hsa' hsb' hA hB,
        subMulTrace hsa (hasTermTrace _ _ (hw.termSubst ha).isUTerm) (hasTermTrace _ _ (hw.termSubst hb).isUTerm) hsa' hsb' hA' hB'⟩
end PeanisBridge.TraceStepTermAgreement

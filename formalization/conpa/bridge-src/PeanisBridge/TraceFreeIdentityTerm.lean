import PeanisBridge.TraceFreeShiftFormula
import PeanisBridge.TraceBaseMaps
namespace PeanisBridge.TraceFreeIdentityTerm
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceLiftIteration PeanisBridge.TraceBaseMaps PeanisBridge.TraceBoundedTermMap PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def freeW (k : V) : V := iterW ?[(^&(0:V))] k

theorem freeWWell (k : V) : IsSemitermVec ℒₒᵣ (1+k) k (freeW k) := by
  have h := iterBoundedMap (atBoundedMap (IsSemiterm.fvar (L:=ℒₒᵣ) 0 (0:V)) 0) k
  simpa [freeW] using h.2.1

theorem freeWShape (k : V) : ∀ z<1+k, (z<k → (freeW k).[z] = ^#z) ∧ (k≤z → (freeW k).[z] = ^&(0:V)) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold freeW; definability
  | zero =>
    intro z hz; have e : z=0 := by simpa [lt_one_iff_eq_zero] using hz
    subst z; constructor
    · intro h; exact False.elim (not_lt_zero h)
    · intro _; simp [freeW]
  | succ k ih =>
    intro z hz
    rcases zero_or_succ z with rfl | ⟨i,rfl⟩
    · constructor
      · intro _; simp [freeW,qVec]
      · intro h; exact False.elim (not_lt_of_ge h (by simp : (0:V)<k+1))
    · have hi : i<1+k := by rw [←add_assoc] at hz; simpa using hz
      have hw := freeWWell k
      have he : (freeW (k+1)).[i+1] = termBShift ℒₒᵣ ((freeW k).[i]) := by
        rw [freeW,iterW_succ]
        change (qVec ℒₒᵣ (freeW k)).[i+1] = termBShift ℒₒᵣ ((freeW k).[i])
        simp [qVec,hw.lh,nth_termBShiftVec hw.isUTerm hi]
      constructor
      · intro h
        have hh : i<k := by simpa using h
        rw [he,(ih i hi).1 hh,termBShift_bvar]
      · intro h
        have hh : k≤i := by simpa using h
        rw [he,(ih i hi).2 hh,termBShift_fvar]

theorem freeWIndex (k z : V) (hz : z<1+k) : sigmaTermCode k ((freeW k).[z]) = forkV 0 z := by
  rcases lt_or_ge z k with h | h
  · rw [(freeWShape k z hz).1 h,sigmaTermCode_bvar]
  · have e : z=k := le_antisymm (lt_succ_iff_le.mp (by simpa [add_comm] using hz)) h
    subst z
    rw [(freeWShape k k hz).2 le_rfl,sigmaTermCode_fvar,add_zero]
theorem freeIdentityTerm (k t : V) (ht : IsSemiterm ℒₒᵣ (1+k) t) :
    sigmaTermCode (1+k) t = sigmaTermCode k (termSubst ℒₒᵣ (freeW k) (termShift ℒₒᵣ t)) := by
  have hw := freeWWell k
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => unfold freeW; definability
  | bvar z hz =>
    rw [termShift_bvar,termSubst_bvar,sigmaTermCode_bvar,freeWIndex k z hz]
  | fvar x =>
    rw [termShift_fvar,termSubst_fvar,sigmaTermCode_fvar,sigmaTermCode_fvar]
    rw [show 1+k+x=k+(x+1) by ac_rfl]
  | func c f v hf hv ih =>
    rcases isFunc_iff_LOR.mp hf with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v
      rw [termShift_func hf hv.isUTerm,termShiftVec_nil,termSubst_func hf (by simp),termSubstVec_nil]
      change sigmaTermCode (1+k) (^func 0 (zeroIndex:V) 0) = sigmaTermCode k (^func 0 (zeroIndex:V) 0)
      rw [←qqZero_eq_qqFunc,sigmaTermCode_zero,sigmaTermCode_zero]
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v
      rw [termShift_func hf hv.isUTerm,termShiftVec_nil,termSubst_func hf (by simp),termSubstVec_nil]
      change sigmaTermCode (1+k) (^func 0 (oneIndex:V) 0) = sigmaTermCode k (^func 0 (oneIndex:V) 0)
      rw [←qqOne_eq_qqFunc,sigmaTermCode_one,sigmaTermCode_one]
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha : IsSemiterm ℒₒᵣ (1+k) a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb : IsSemiterm ℒₒᵣ (1+k) b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termShift_func hf hv.isUTerm,termShiftVec_cons₂ ha.isUTerm hb.isUTerm]
      have hv' : IsUTermVec ℒₒᵣ (2:V) (?[termShift ℒₒᵣ a,termShift ℒₒᵣ b]) := IsUTermVec.mkSeq₂_iff.mpr ⟨ha.isUTerm.termShift,hb.isUTerm.termShift⟩
      rw [termSubst_func hf hv',termSubstVec_cons₂ ha.isUTerm.termShift hb.isUTerm.termShift]
      change sigmaTermCode (1+k) (a ^+ b) = sigmaTermCode k (termSubst ℒₒᵣ (freeW k) (termShift ℒₒᵣ a) ^+ termSubst ℒₒᵣ (freeW k) (termShift ℒₒᵣ b))
      rw [sigmaTermCode_add ha.isUTerm hb.isUTerm,sigmaTermCode_add (hw.termSubst ha.termShift).isUTerm (hw.termSubst hb.termShift).isUTerm]
      rw [show sigmaTermCode (1+k) a = _ by simpa using ih 0 (by norm_num : (0:V)<2),show sigmaTermCode (1+k) b = _ by simpa using ih 1 (by norm_num : (1:V)<2)]
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha : IsSemiterm ℒₒᵣ (1+k) a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb : IsSemiterm ℒₒᵣ (1+k) b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termShift_func hf hv.isUTerm,termShiftVec_cons₂ ha.isUTerm hb.isUTerm]
      have hv' : IsUTermVec ℒₒᵣ (2:V) (?[termShift ℒₒᵣ a,termShift ℒₒᵣ b]) := IsUTermVec.mkSeq₂_iff.mpr ⟨ha.isUTerm.termShift,hb.isUTerm.termShift⟩
      rw [termSubst_func hf hv',termSubstVec_cons₂ ha.isUTerm.termShift hb.isUTerm.termShift]
      change sigmaTermCode (1+k) (a ^* b) = sigmaTermCode k (termSubst ℒₒᵣ (freeW k) (termShift ℒₒᵣ a) ^* termSubst ℒₒᵣ (freeW k) (termShift ℒₒᵣ b))
      rw [sigmaTermCode_mul ha.isUTerm hb.isUTerm,sigmaTermCode_mul (hw.termSubst ha.termShift).isUTerm (hw.termSubst hb.termShift).isUTerm]
      rw [show sigmaTermCode (1+k) a = _ by simpa using ih 0 (by norm_num : (0:V)<2),show sigmaTermCode (1+k) b = _ by simpa using ih 1 (by norm_num : (1:V)<2)]
end PeanisBridge.TraceFreeIdentityTerm

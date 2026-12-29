import PeanisBridge.TraceFreeIdentityTerm
namespace PeanisBridge.TraceFreeIdentityFormula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TraceFreeIdentityTerm PeanisBridge.TraceLiftIteration
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem freeWSucc (k : V) : freeW (k+1) = qVec ℒₒᵣ (freeW k) := by simp [freeW]

theorem freeIdentityRel (k a R v : V) (hR : (ℒₒᵣ).IsRel a R) (hv : IsSemitermVec ℒₒᵣ a (1+k) v) :
    relCode (1+k) R v = relCode k R (termSubstVec ℒₒᵣ a (freeW k) (termShiftVec ℒₒᵣ a v)) := by
  have hw := freeWWell k
  have hv' := hv.termShiftVec
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change relCode (1+k) (eqIndex:V) v = relCode k (eqIndex:V) (termSubstVec ℒₒᵣ 2 (freeW k) (termShiftVec ℒₒᵣ 2 v))
    simp [relCode,nth_termSubstVec hv'.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv'.isUTerm (by norm_num : (1:V)<2),nth_termShiftVec hv.isUTerm (by norm_num : (0:V)<2),nth_termShiftVec hv.isUTerm (by norm_num : (1:V)<2)]
    rw [freeIdentityTerm k _ (hv.nth (by norm_num : (0:V)<2)),freeIdentityTerm k _ (hv.nth (by norm_num : (1:V)<2))]
  · change relCode (1+k) (ltIndex:V) v = relCode k (ltIndex:V) (termSubstVec ℒₒᵣ 2 (freeW k) (termShiftVec ℒₒᵣ 2 v))
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn,nth_termSubstVec hv'.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv'.isUTerm (by norm_num : (1:V)<2),nth_termShiftVec hv.isUTerm (by norm_num : (0:V)<2),nth_termShiftVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    have hA := freeIdentityTerm (k+1) _ (by simpa [add_assoc] using ha.termBShift)
    have hB := freeIdentityTerm (k+1) _ (by simpa [add_assoc] using hb.termBShift)
    rw [freeWSucc,←termBShift_termShift ha,substs_qVec_bShift ha.termShift hw] at hA
    rw [freeWSucc,←termBShift_termShift hb,substs_qVec_bShift hb.termShift hw] at hB
    simpa [add_assoc,hA,hB]

theorem freeIdentityFormulaAux {n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    0<n → sigmaFormulaCode n p = sigmaFormulaCode (n-1) (subst ℒₒᵣ (freeW (n-1)) (shift ℒₒᵣ p)) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => unfold freeW; definability
  | rel n a R v hr hv =>
    intro hn
    have hnv : 1+(n-1)=n := by rw [add_comm]; exact sub_add_self_of_le (by simpa using succ_le_iff_lt.mpr hn)
    have ha : IsSemitermVec ℒₒᵣ a (1+(n-1)) v := by simpa [hnv] using hv
    have he := freeIdentityRel (n-1) a R v hr ha
    rw [hnv] at he
    rw [shift_rel hr hv.isUTerm,substs_rel hr hv.termShiftVec.isUTerm,sigmaFormulaCode_rel _ hr hv.isUTerm,sigmaFormulaCode_rel _ hr ((freeWWell (n-1)).termSubstVec ha.termShiftVec).isUTerm]
    exact he
  | nrel n a R v hr hv =>
    intro hn
    have hnv : 1+(n-1)=n := by rw [add_comm]; exact sub_add_self_of_le (by simpa using succ_le_iff_lt.mpr hn)
    have ha : IsSemitermVec ℒₒᵣ a (1+(n-1)) v := by simpa [hnv] using hv
    have he := freeIdentityRel (n-1) a R v hr ha
    rw [hnv] at he
    rw [shift_nrel hr hv.isUTerm,substs_nrel hr hv.termShiftVec.isUTerm,sigmaFormulaCode_nrel _ hr hv.isUTerm,sigmaFormulaCode_nrel _ hr ((freeWWell (n-1)).termSubstVec ha.termShiftVec).isUTerm,he]
  | verum => intro _; simp
  | falsum => intro _; simp
  | and n p q hp hq ihp ihq =>
    intro hn
    have hnv : 1+(n-1)=n := by rw [add_comm]; exact sub_add_self_of_le (by simpa using succ_le_iff_lt.mpr hn)
    have hp' : IsSemiformula ℒₒᵣ (1+(n-1)) (shift ℒₒᵣ p) := by simpa [hnv] using hp.shift
    have hq' : IsSemiformula ℒₒᵣ (1+(n-1)) (shift ℒₒᵣ q) := by simpa [hnv] using hq.shift
    rw [shift_and hp.isUFormula hq.isUFormula,substs_and hp.isUFormula.shift hq.isUFormula.shift,sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_and _ (hp'.subst (freeWWell (n-1))).isUFormula (hq'.subst (freeWWell (n-1))).isUFormula,ihp hn,ihq hn]
  | or n p q hp hq ihp ihq =>
    intro hn
    have hnv : 1+(n-1)=n := by rw [add_comm]; exact sub_add_self_of_le (by simpa using succ_le_iff_lt.mpr hn)
    have hp' : IsSemiformula ℒₒᵣ (1+(n-1)) (shift ℒₒᵣ p) := by simpa [hnv] using hp.shift
    have hq' : IsSemiformula ℒₒᵣ (1+(n-1)) (shift ℒₒᵣ q) := by simpa [hnv] using hq.shift
    rw [shift_or hp.isUFormula hq.isUFormula,substs_or hp.isUFormula.shift hq.isUFormula.shift,sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_or _ (hp'.subst (freeWWell (n-1))).isUFormula (hq'.subst (freeWWell (n-1))).isUFormula,ihp hn,ihq hn]
  | all n p hp ih =>
    intro hn
    have hs : n-1+1=n := sub_add_self_of_le (by simpa using succ_le_iff_lt.mpr hn)
    have hp' : IsSemiformula ℒₒᵣ (1+n) (shift ℒₒᵣ p) := by simpa [add_comm] using hp.shift
    have hc := ih (by simp)
    rw [show n+1-1=n by simp] at hc
    rw [shift_all hp.isUFormula,substs_all hp.isUFormula.shift,←freeWSucc,hs,sigmaFormulaCode_all _ hp.isUFormula,sigmaFormulaCode_all _ (hp'.subst (freeWWell n)).isUFormula,hs,hc]
  | exs n p hp ih =>
    intro hn
    have hs : n-1+1=n := sub_add_self_of_le (by simpa using succ_le_iff_lt.mpr hn)
    have hp' : IsSemiformula ℒₒᵣ (1+n) (shift ℒₒᵣ p) := by simpa [add_comm] using hp.shift
    have hc := ih (by simp)
    rw [show n+1-1=n by simp] at hc
    rw [shift_exs hp.isUFormula,substs_ex hp.isUFormula.shift,←freeWSucc,hs,sigmaFormulaCode_ex _ hp.isUFormula,sigmaFormulaCode_ex _ (hp'.subst (freeWWell n)).isUFormula,hs,hc]

theorem freeIdentityFormula {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    sigmaFormulaCode 1 p = sigmaFormulaCode 0 (free ℒₒᵣ p) := by
  simpa [free,substs1,freeW] using freeIdentityFormulaAux hp (by simp)
end PeanisBridge.TraceFreeIdentityFormula

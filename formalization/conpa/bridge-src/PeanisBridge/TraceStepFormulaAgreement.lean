import PeanisBridge.TraceStepTermAgreement
namespace PeanisBridge.TraceStepFormulaAgreement
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceBoundedTermMap PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement PeanisBridge.TraceStepTermAgreement PeanisBridge.TraceStepTemplate PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem stepRelAgreement {i k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsSemitermVec ℒₒᵣ k (1+i) v) :
    ∃ y : V, PAForm y ∧ FSub (stepS i) (relCode (1+i) R v) y ∧
      FSub (atSuccS i) (relCode (2+i) R (termSubstVec ℒₒᵣ k (templateW i) v)) y := by
  have hs := stepSortAt i
  have haS := atSuccSortAt i
  have hw := templateWWell i
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change ∃ y : V, PAForm y ∧ FSub (stepS i) (relCode (1+i) (eqIndex:V) v) y ∧ FSub (atSuccS i) (relCode (2+i) (eqIndex:V) (termSubstVec ℒₒᵣ 2 (templateW i) v)) y
    simp [relCode,nth_termSubstVec hv.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    obtain ⟨a',hA,ha₁,ha₂⟩ := stepTermAgreement i _ ha
    obtain ⟨b',hB,hb₁,hb₂⟩ := stepTermAgreement i _ hb
    exact ⟨eqCode a' b',paEq hA hB,subEqTrace hs (hasTermTrace _ _ ha.isUTerm) (hasTermTrace _ _ hb.isUTerm) hA hB ha₁ hb₁,
      subEqTrace haS (hasTermTrace _ _ (hw.termSubst ha).isUTerm) (hasTermTrace _ _ (hw.termSubst hb).isUTerm) hA hB ha₂ hb₂⟩
  · change ∃ y : V, PAForm y ∧ FSub (stepS i) (relCode (1+i) (ltIndex:V) v) y ∧ FSub (atSuccS i) (relCode (2+i) (ltIndex:V) (termSubstVec ℒₒᵣ 2 (templateW i) v)) y
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn,nth_termSubstVec hv.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    obtain ⟨a',hA,ha₁,ha₂⟩ := stepTermAgreement (i+1) _ (by simpa [add_assoc] using ha.termBShift)
    obtain ⟨b',hB,hb₁,hb₂⟩ := stepTermAgreement (i+1) _ (by simpa [add_assoc] using hb.termBShift)
    have hw' : templateW (i+1) = qVec ℒₒᵣ (templateW i) := by simp [templateW]
    rw [hw',substs_qVec_bShift ha hw] at ha₂
    rw [hw',substs_qVec_bShift hb hw] at hb₂
    have h1 := subLessTrace hs (hasTermTrace (1+i+1) _ ha.isUTerm.termBShift) (hasTermTrace (1+i+1) _ hb.isUTerm.termBShift) hA hB
      (by simpa [stepS,add_assoc] using ha₁) (by simpa [stepS,add_assoc] using hb₁)
    have h2 := subLessTrace haS (hasTermTrace (2+i+1) _ (hw.termSubst ha).isUTerm.termBShift) (hasTermTrace (2+i+1) _ (hw.termSubst hb).isUTerm.termBShift) hA hB
      (by simpa [atSuccS,add_assoc] using ha₂) (by simpa [atSuccS,add_assoc] using hb₂)
    exact ⟨lessCode a' b',paLess hA hB,h1,h2⟩

def StepMotive (B n w p q : V) : Prop :=
  ∀ i<B, i+p<B → n=1+i → w=templateW i →
    ∃ y : V, PAForm y ∧ FSub (stepS i) (sigmaFormulaCode (1+i) p) y ∧ FSub (atSuccS i) (sigmaFormulaCode (2+i) q) y

instance stepMotiveDefinable (B : V) : 𝚺ᴬ₁-Relation₄ (StepMotive B : V→V→V→V→Prop) := by
  unfold StepMotive templateW stepS atSuccS succTerm vCode; definability

theorem stepMotiveAll (B : V) : ∀ {n p w : V}, IsSemiformula ℒₒᵣ n p → StepMotive B n w p (subst ℒₒᵣ w p) := by
  apply semiformula_subst_induction (L:=ℒₒᵣ) (P:=StepMotive B)
  · exact stepMotiveDefinable B
  · intro n w k R v hR hv i hi hsmall hn hw
    subst n; subst w
    have hm := templateWWell i
    rw [sigmaFormulaCode_rel _ hR hv.isUTerm,sigmaFormulaCode_rel _ hR (hm.termSubstVec hv).isUTerm]
    exact stepRelAgreement hR hv
  · intro n w k R v hR hv i hi hsmall hn hw
    subst n; subst w
    have hm := templateWWell i
    rw [sigmaFormulaCode_nrel _ hR hv.isUTerm,sigmaFormulaCode_nrel _ hR (hm.termSubstVec hv).isUTerm]
    obtain ⟨y,hy,h₁,h₂⟩ := stepRelAgreement hR hv
    exact ⟨negCode y,paNeg hy,subNegTrace (stepSortAt i) h₁,subNegTrace (atSuccSortAt i) h₂⟩
  · intro n w i hi hsmall hn hw
    rw [sigmaFormulaCode_verum,sigmaFormulaCode_verum]
    exact ⟨impCode 0 0,paImp paBot paBot,subImpTrace (stepSortAt i) (subBotTrace (stepSortAt i)) (subBotTrace (stepSortAt i)),
      subImpTrace (atSuccSortAt i) (subBotTrace (atSuccSortAt i)) (subBotTrace (atSuccSortAt i))⟩
  · intro n w i hi hsmall hn hw
    rw [sigmaFormulaCode_falsum,sigmaFormulaCode_falsum]
    exact ⟨0,paBot,subBotTrace (stepSortAt i),subBotTrace (atSuccSortAt i)⟩
  · intro n w p q hp hq ihp ihq i hi hsmall hn hw
    subst n; subst w
    have hm := templateWWell i
    obtain ⟨a,ha,ha₁,ha₂⟩ := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_left p q) i) hsmall) rfl rfl
    obtain ⟨b,hb,hb₁,hb₂⟩ := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_right p q) i) hsmall) rfl rfl
    rw [sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_and _ (hp.subst hm).isUFormula (hq.subst hm).isUFormula]
    exact ⟨andCode a b,paAnd ha hb,subAndTrace (stepSortAt i) ha₁ hb₁,subAndTrace (atSuccSortAt i) ha₂ hb₂⟩
  · intro n w p q hp hq ihp ihq i hi hsmall hn hw
    subst n; subst w
    have hm := templateWWell i
    obtain ⟨a,ha,ha₁,ha₂⟩ := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_left p q) i) hsmall) rfl rfl
    obtain ⟨b,hb,hb₁,hb₂⟩ := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_right p q) i) hsmall) rfl rfl
    rw [sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_or _ (hp.subst hm).isUFormula (hq.subst hm).isUFormula]
    exact ⟨orCode a b,paOr ha hb,subOrTrace (stepSortAt i) ha₁ hb₁,subOrTrace (atSuccSortAt i) ha₂ hb₂⟩
  · intro n w p hp ih i hi hsmall hn hw
    subst n; subst w
    have hm := templateWWell i
    have hle : i+1+p ≤ i+(^∀ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_forall p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    obtain ⟨a,ha,ha₁,ha₂⟩ := ih (i+1) hi' hsmall' (by rw [add_assoc]) (by simp [templateW])
    rw [sigmaFormulaCode_all _ hp.isUFormula,sigmaFormulaCode_all _ (hp.subst hm.qVec).isUFormula]
    exact ⟨allCode a,paAll ha,subAllTrace (stepSortAt i) (by simpa [stepS,add_assoc] using ha₁),subAllTrace (atSuccSortAt i) (by simpa [atSuccS,add_assoc] using ha₂)⟩
  · intro n w p hp ih i hi hsmall hn hw
    subst n; subst w
    have hm := templateWWell i
    have hle : i+1+p ≤ i+(^∃ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_exists p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    obtain ⟨a,ha,ha₁,ha₂⟩ := ih (i+1) hi' hsmall' (by rw [add_assoc]) (by simp [templateW])
    rw [sigmaFormulaCode_ex _ hp.isUFormula,sigmaFormulaCode_ex _ (hp.subst hm.qVec).isUFormula]
    exact ⟨exCode a,paEx ha,subExTrace (stepSortAt i) (by simpa [stepS,add_assoc] using ha₁),subExTrace (atSuccSortAt i) (by simpa [atSuccS,add_assoc] using ha₂)⟩

theorem stepFormulaAgreement {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    ∃ y : V, PAForm y ∧ FSub (forkV 4 0) (sigmaFormulaCode 1 p) y ∧
      FSub (forkV 2 (succTerm (vCode 0))) (sigmaFormulaCode 2 (template p)) y := by
  have h := stepMotiveAll (p+1) hp (w:=templateW 0)
  have h' := h 0 (by simp) (by simp) (by simp) rfl
  simpa [stepS,atSuccS,templateW,template] using h'
end PeanisBridge.TraceStepFormulaAgreement

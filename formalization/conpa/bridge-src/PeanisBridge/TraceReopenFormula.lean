import PeanisBridge.TraceReopenTerm
namespace PeanisBridge.TraceReopenFormula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement PeanisBridge.TraceReopenNum PeanisBridge.TraceReopenTerm PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem reopenRel {i n k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsSemitermVec ℒₒᵣ k n v) :
    ∃ y : V, PAForm y ∧ FSub (templateS i) (relCode n R v) y ∧ FSub (atVarS i) y (relCode n R v) := by
  have hs := templateSortAt i
  have haS := atVarSortAt i
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change ∃ y : V, PAForm y ∧ FSub (templateS i) (relCode n (eqIndex:V) v) y ∧ FSub (atVarS i) y (relCode n (eqIndex:V) v)
    simp [relCode]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    obtain ⟨a',hA,ha₁,ha₂⟩ := reopenTerm i n _ ha
    obtain ⟨b',hB,hb₁,hb₂⟩ := reopenTerm i n _ hb
    exact ⟨eqCode a' b',paEq hA hB,subEqTrace hs (hasTermTrace _ _ ha.isUTerm) (hasTermTrace _ _ hb.isUTerm) hA hB ha₁ hb₁,
      subEqTrace haS hA hB (hasTermTrace _ _ ha.isUTerm) (hasTermTrace _ _ hb.isUTerm) ha₂ hb₂⟩
  · change ∃ y : V, PAForm y ∧ FSub (templateS i) (relCode n (ltIndex:V) v) y ∧ FSub (atVarS i) y (relCode n (ltIndex:V) v)
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hb := hv.nth (by norm_num : (1:V)<2)
    obtain ⟨a',hA,ha₁,ha₂⟩ := reopenTerm (i+1) (n+1) _ ha.termBShift
    obtain ⟨b',hB,hb₁,hb₂⟩ := reopenTerm (i+1) (n+1) _ hb.termBShift
    have haT := hasTermTrace (n+1) _ ha.isUTerm.termBShift
    have hbT := hasTermTrace (n+1) _ hb.isUTerm.termBShift
    have h1 := subLessTrace hs haT hbT hA hB (by simpa [templateS] using ha₁) (by simpa [templateS] using hb₁)
    have h2 := subLessTrace haS hA hB haT hbT (by simpa [atVarS] using ha₂) (by simpa [atVarS] using hb₂)
    exact ⟨lessCode a' b',paLess hA hB,h1,h2⟩

def ReopenMotive (B n _w p _q : V) : Prop := ∀ i<B, i+p<B →
    ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n p) y ∧ FSub (atVarS i) y (sigmaFormulaCode n p)

instance reopenMotiveDefinable (B : V) : 𝚺ᴬ₁-Relation₄ (ReopenMotive B : V→V→V→V→Prop) := by
  unfold ReopenMotive templateS atVarS vCode; definability

theorem reopenMotiveAll (B : V) : ∀ {n p w : V}, IsSemiformula ℒₒᵣ n p → ReopenMotive B n w p (subst ℒₒᵣ w p) := by
  apply semiformula_subst_induction (L:=ℒₒᵣ) (P:=ReopenMotive B)
  · exact reopenMotiveDefinable B
  · intro n w k R v hR hv i hi hsmall
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n (^rel k R v)) y ∧ FSub (atVarS i) y (sigmaFormulaCode n (^rel k R v))
    rw [sigmaFormulaCode_rel _ hR hv.isUTerm]
    exact reopenRel hR hv
  · intro n w k R v hR hv i hi hsmall
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n (^nrel k R v)) y ∧ FSub (atVarS i) y (sigmaFormulaCode n (^nrel k R v))
    rw [sigmaFormulaCode_nrel _ hR hv.isUTerm]
    obtain ⟨y,hy,h₁,h₂⟩ := reopenRel (i:=i) hR hv
    exact ⟨negCode y,paNeg hy,subNegTrace (templateSortAt i) h₁,subNegTrace (atVarSortAt i) h₂⟩
  · intro n w i hi hsmall
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n ^⊤) y ∧ FSub (atVarS i) y (sigmaFormulaCode n ^⊤)
    rw [sigmaFormulaCode_verum]
    exact ⟨impCode 0 0,paImp paBot paBot,subImpTrace (templateSortAt i) (subBotTrace (templateSortAt i)) (subBotTrace (templateSortAt i)),
      subImpTrace (atVarSortAt i) (subBotTrace (atVarSortAt i)) (subBotTrace (atVarSortAt i))⟩
  · intro n w i hi hsmall
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n ^⊥) y ∧ FSub (atVarS i) y (sigmaFormulaCode n ^⊥)
    rw [sigmaFormulaCode_falsum]
    exact ⟨0,paBot,subBotTrace (templateSortAt i),subBotTrace (atVarSortAt i)⟩
  · intro n w p q hp hq ihp ihq i hi hsmall
    obtain ⟨a,ha,ha₁,ha₂⟩ := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_left p q) i) hsmall)
    obtain ⟨b,hb,hb₁,hb₂⟩ := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_right p q) i) hsmall)
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n (p ^⋏ q)) y ∧ FSub (atVarS i) y (sigmaFormulaCode n (p ^⋏ q))
    rw [sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula]
    exact ⟨andCode a b,paAnd ha hb,subAndTrace (templateSortAt i) ha₁ hb₁,subAndTrace (atVarSortAt i) ha₂ hb₂⟩
  · intro n w p q hp hq ihp ihq i hi hsmall
    obtain ⟨a,ha,ha₁,ha₂⟩ := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_left p q) i) hsmall)
    obtain ⟨b,hb,hb₁,hb₂⟩ := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_right p q) i) hsmall)
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n (p ^⋎ q)) y ∧ FSub (atVarS i) y (sigmaFormulaCode n (p ^⋎ q))
    rw [sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula]
    exact ⟨orCode a b,paOr ha hb,subOrTrace (templateSortAt i) ha₁ hb₁,subOrTrace (atVarSortAt i) ha₂ hb₂⟩
  · intro n w p hp ih i hi hsmall
    have hle : i+1+p ≤ i+(^∀ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_forall p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    obtain ⟨a,ha,ha₁,ha₂⟩ := ih (i+1) hi' hsmall'
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n (^∀ p)) y ∧ FSub (atVarS i) y (sigmaFormulaCode n (^∀ p))
    rw [sigmaFormulaCode_all _ hp.isUFormula]
    exact ⟨allCode a,paAll ha,subAllTrace (templateSortAt i) (by simpa [templateS] using ha₁),subAllTrace (atVarSortAt i) (by simpa [atVarS] using ha₂)⟩
  · intro n w p hp ih i hi hsmall
    have hle : i+1+p ≤ i+(^∃ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_exists p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    obtain ⟨a,ha,ha₁,ha₂⟩ := ih (i+1) hi' hsmall'
    change ∃ y : V, PAForm y ∧ FSub (templateS i) (sigmaFormulaCode n (^∃ p)) y ∧ FSub (atVarS i) y (sigmaFormulaCode n (^∃ p))
    rw [sigmaFormulaCode_ex _ hp.isUFormula]
    exact ⟨exCode a,paEx ha,subExTrace (templateSortAt i) (by simpa [templateS] using ha₁),subExTrace (atVarSortAt i) (by simpa [atVarS] using ha₂)⟩

def Reopenable (p q : V) : Prop := PAForm p ∧ PAForm q ∧ FSub (forkV 5 0) p q ∧ FSub (forkV 2 (vCode 0)) q p

theorem reopenFormula {n p : V} (hp : IsSemiformula ℒₒᵣ n p) : ∃ q : V, Reopenable (sigmaFormulaCode n p) q := by
  have h := reopenMotiveAll (p+1) hp (w:=0)
  obtain ⟨q,hq,h₁,h₂⟩ := h 0 (by simp) (by simp)
  exact ⟨q,paFormulaTrace n _ hp.isUFormula,hq,by simpa [templateS] using h₁,by simpa [atVarS] using h₂⟩

theorem reopenNeg {p q : V} (h : Reopenable p q) : Reopenable (negCode p) (negCode q) :=
  ⟨paNeg h.1,paNeg h.2.1,subNegTrace (liftSort upSort) h.2.2.1,subNegTrace (atSort (hasVar 0)) h.2.2.2⟩
end PeanisBridge.TraceReopenFormula

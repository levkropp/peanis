import PeanisBridge.TraceIdentityMap

namespace PeanisBridge.TraceIdentityFormula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermScope PeanisBridge.TraceFormulaScope PeanisBridge.TraceFormulaScopeRules PeanisBridge.TraceLiftIteration PeanisBridge.TraceIdentityMap PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TraceModelRelation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem iterIdentityMap {n m w F : V} (h : IdentityTermMap n m w F) (k : V) :
    IdentityTermMap (n+k) (m+k) (iterW w k) F := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using h
  | succ k ih => simpa [add_assoc] using liftIdentityTermMap ih

theorem identityRelCode {n m w F k R v : V} (hm : IdentityTermMap n m w F) (hR : (ℒₒᵣ).IsRel k R)
    (hv : IsSemitermVec ℒₒᵣ k n v)
    (hb : ∀ x : V, x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v) → x<F) :
    relCode n R v = relCode m R (termSubstVec ℒₒᵣ k w v) := by
  have hw := hm.1
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change relCode n (eqIndex:V) v = relCode m (eqIndex:V) (termSubstVec ℒₒᵣ 2 w v)
    simp [relCode,nth_termSubstVec hv.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hc := hv.nth (by norm_num : (1:V)<2)
    rw [identityTermCode hm ha (termBoundFromVector hv.isUTerm (by norm_num : (0:V)<2) hb),identityTermCode hm hc (termBoundFromVector hv.isUTerm (by norm_num : (1:V)<2) hb)]
  · change relCode n (ltIndex:V) v = relCode m (ltIndex:V) (termSubstVec ℒₒᵣ 2 w v)
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn,nth_termSubstVec hv.isUTerm (by norm_num : (0:V)<2),nth_termSubstVec hv.isUTerm (by norm_num : (1:V)<2)]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hc := hv.nth (by norm_num : (1:V)<2)
    have hba := freeBoundTermBShift ha.isUTerm (termBoundFromVector hv.isUTerm (by norm_num : (0:V)<2) hb)
    have hbc := freeBoundTermBShift hc.isUTerm (termBoundFromVector hv.isUTerm (by norm_num : (1:V)<2) hb)
    have hsa := identityTermCode (liftIdentityTermMap hm) ha.termBShift hba
    have hsc := identityTermCode (liftIdentityTermMap hm) hc.termBShift hbc
    rw [substs_qVec_bShift ha hw] at hsa
    rw [substs_qVec_bShift hc hw] at hsc
    rw [hsa,hsc]

/-- The recursion hypothesis is Sigma-one: the varying depth i is bounded
    by B and the original formula code p leaves room for every child. -/
def IdMotive (n m w F B n' w' p y : V) : Prop :=
  ∀ i<B, i+p<B → n'=n+i → w'=iterW w i → FormulaFreeBound F p →
    sigmaFormulaCode (n+i) p = sigmaFormulaCode (m+i) y

instance idMotiveDefinable (n m w F B : V) : 𝚺ᴬ₁-Relation₄ (IdMotive n m w F B) := by
  unfold IdMotive; definability

theorem idMotiveAll {n m w F B : V} (hm : IdentityTermMap n m w F) :
    ∀ {n' p w' : V}, IsSemiformula ℒₒᵣ n' p → IdMotive n m w F B n' w' p (subst ℒₒᵣ w' p) := by
  apply semiformula_subst_induction (L:=ℒₒᵣ) (P:=IdMotive n m w F B)
  · exact idMotiveDefinable n m w F B
  · intro n' w' k R v hR hv i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterIdentityMap hm i
    rw [sigmaFormulaCode_rel _ hR hv.isUTerm,sigmaFormulaCode_rel _ hR (hmi.1.termSubstVec hv).isUTerm]
    exact identityRelCode hmi hR hv (fun x hx=>formulaFreeBoundOfMem hb (by rwa [freeVariables_rel hR hv.isUTerm]))
  · intro n' w' k R v hR hv i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterIdentityMap hm i
    rw [sigmaFormulaCode_nrel _ hR hv.isUTerm,sigmaFormulaCode_nrel _ hR (hmi.1.termSubstVec hv).isUTerm]
    rw [identityRelCode hmi hR hv (fun x hx=>formulaFreeBoundOfMem hb (by rwa [freeVariables_nrel hR hv.isUTerm]))]
  · intro n' w' i hi hsmall hn hw hb
    rw [sigmaFormulaCode_verum,sigmaFormulaCode_verum]
  · intro n' w' i hi hsmall hn hw hb
    rw [sigmaFormulaCode_falsum,sigmaFormulaCode_falsum]
  · intro n' w' p q hp hq ihp ihq i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterIdentityMap hm i
    have hbp : FormulaFreeBound F p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound F q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    have hsp := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_left p q) i) hsmall) rfl rfl hbp
    have hsq := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_right p q) i) hsmall) rfl rfl hbq
    rw [sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_and _ (hp.subst hmi.1).isUFormula (hq.subst hmi.1).isUFormula]
    rw [hsp,hsq]
  · intro n' w' p q hp hq ihp ihq i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterIdentityMap hm i
    have hbp : FormulaFreeBound F p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound F q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    have hsp := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_left p q) i) hsmall) rfl rfl hbp
    have hsq := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_right p q) i) hsmall) rfl rfl hbq
    rw [sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_or _ (hp.subst hmi.1).isUFormula (hq.subst hmi.1).isUFormula]
    rw [hsp,hsq]
  · intro n' w' p hp ih i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterIdentityMap hm i
    have hbp : FormulaFreeBound F p := by unfold FormulaFreeBound at *; rwa [freeVariables_all hp.isUFormula] at hb
    have hle : i+1+p ≤ i+(^∀ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_forall p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    have hsub := ih (i+1) hi' hsmall' (by rw [add_assoc]) (by rw [iterW_succ]) hbp
    rw [sigmaFormulaCode_all _ hp.isUFormula,sigmaFormulaCode_all _ (hp.subst (hmi.1.qVec)).isUFormula]
    rw [show sigmaFormulaCode (n+i+1) p = sigmaFormulaCode (m+i+1) (subst ℒₒᵣ (qVec ℒₒᵣ (iterW w i)) p) by simpa [add_assoc] using hsub]
  · intro n' w' p hp ih i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterIdentityMap hm i
    have hbp : FormulaFreeBound F p := by unfold FormulaFreeBound at *; rwa [freeVariables_exs hp.isUFormula] at hb
    have hle : i+1+p ≤ i+(^∃ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_exists p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    have hsub := ih (i+1) hi' hsmall' (by rw [add_assoc]) (by rw [iterW_succ]) hbp
    rw [sigmaFormulaCode_ex _ hp.isUFormula,sigmaFormulaCode_ex _ (hp.subst (hmi.1.qVec)).isUFormula]
    rw [show sigmaFormulaCode (n+i+1) p = sigmaFormulaCode (m+i+1) (subst ℒₒᵣ (qVec ℒₒᵣ (iterW w i)) p) by simpa [add_assoc] using hsub]

theorem formulaIdentityCode {n m w F p : V} (hm : IdentityTermMap n m w F) (hp : IsSemiformula ℒₒᵣ n p) (hb : FormulaFreeBound F p) :
    sigmaFormulaCode n p = sigmaFormulaCode m (subst ℒₒᵣ w p) := by
  have h := idMotiveAll (B:=p+1) hm hp (w':=w)
  have h' := h 0 (by simp) (by simp) (by simp) (by simp) hb
  simpa using h'
theorem fvarFormulaIdentity {n p : V} (hp : IsSemiformula ℒₒᵣ n p) (hb : FormulaFreeBound 0 p) :
    sigmaFormulaCode n p = sigmaFormulaCode 0 (subst ℒₒᵣ (fvarVec n) p) :=
  formulaIdentityCode (fvarIdentityMap n) hp hb
end PeanisBridge.TraceIdentityFormula

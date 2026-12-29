import PeanisBridge.TraceRelationSubstitution

namespace PeanisBridge.TraceFormulaSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermScope PeanisBridge.TraceFormulaScope PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceBoundedTermMap PeanisBridge.TraceLiftIteration PeanisBridge.TraceRelationSubstitution
open PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The recursion hypothesis is Sigma-one: the varying depth i is bounded
    by B and the original formula code p leaves room for every child. -/
def SubMotive (s n m w F B n' w' p y : V) : Prop :=
  ∀ i<B, i+p<B → n'=n+i → w'=iterW w i → FormulaFreeBound F p →
    FSub (iterS s i) (sigmaFormulaCode (n+i) p) (sigmaFormulaCode (m+i) y)

instance subMotiveDefinable (s n m w F B : V) : 𝚺ᴬ₁-Relation₄ (SubMotive s n m w F B) := by
  unfold SubMotive; definability

theorem subMotiveAll {s n m w F B : V} (hm : BoundedTermMap s n m w F) :
    ∀ {n' p w' : V}, IsSemiformula ℒₒᵣ n' p → SubMotive s n m w F B n' w' p (subst ℒₒᵣ w' p) := by
  apply semiformula_subst_induction (L:=ℒₒᵣ) (P:=SubMotive s n m w F B)
  · exact subMotiveDefinable s n m w F B
  · intro n' w' k R v hR hv i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterBoundedMap hm i
    rw [sigmaFormulaCode_rel _ hR hv.isUTerm,sigmaFormulaCode_rel _ hR (hmi.2.1.termSubstVec hv).isUTerm]
    exact subRelCode hmi hR hv (fun x hx=>formulaFreeBoundOfMem hb (by rwa [freeVariables_rel hR hv.isUTerm]))
  · intro n' w' k R v hR hv i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterBoundedMap hm i
    rw [sigmaFormulaCode_nrel _ hR hv.isUTerm,sigmaFormulaCode_nrel _ hR (hmi.2.1.termSubstVec hv).isUTerm]
    exact subNegTrace hmi.1 (subRelCode hmi hR hv (fun x hx=>formulaFreeBoundOfMem hb (by rwa [freeVariables_nrel hR hv.isUTerm])))
  · intro n' w' i hi hsmall hn hw hb
    rw [sigmaFormulaCode_verum,sigmaFormulaCode_verum]
    have hs := (iterBoundedMap hm i).1
    exact subImpTrace hs (subBotTrace hs) (subBotTrace hs)
  · intro n' w' i hi hsmall hn hw hb
    rw [sigmaFormulaCode_falsum,sigmaFormulaCode_falsum]
    exact subBotTrace (iterBoundedMap hm i).1
  · intro n' w' p q hp hq ihp ihq i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterBoundedMap hm i
    have hbp : FormulaFreeBound F p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound F q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    have hsp := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_left p q) i) hsmall) rfl rfl hbp
    have hsq := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_K!_right p q) i) hsmall) rfl rfl hbq
    rw [sigmaFormulaCode_and _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_and _ (hp.subst hmi.2.1).isUFormula (hq.subst hmi.2.1).isUFormula]
    exact subAndTrace hmi.1 hsp hsq
  · intro n' w' p q hp hq ihp ihq i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterBoundedMap hm i
    have hbp : FormulaFreeBound F p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound F q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    have hsp := ihp i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_left p q) i) hsmall) rfl rfl hbp
    have hsq := ihq i hi (lt_trans (by simpa [add_comm] using add_lt_add_left (lt_or_right p q) i) hsmall) rfl rfl hbq
    rw [sigmaFormulaCode_or _ hp.isUFormula hq.isUFormula,sigmaFormulaCode_or _ (hp.subst hmi.2.1).isUFormula (hq.subst hmi.2.1).isUFormula]
    exact subOrTrace hmi.1 hsp hsq
  · intro n' w' p hp ih i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterBoundedMap hm i
    have hbp : FormulaFreeBound F p := by unfold FormulaFreeBound at *; rwa [freeVariables_all hp.isUFormula] at hb
    have hle : i+1+p ≤ i+(^∀ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_forall p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    have hsub := ih (i+1) hi' hsmall' (by rw [add_assoc]) (by rw [iterW_succ]) hbp
    rw [iterS_succ] at hsub
    rw [sigmaFormulaCode_all _ hp.isUFormula,sigmaFormulaCode_all _ (hp.subst (hmi.2.1.qVec)).isUFormula]
    exact subAllTrace hmi.1 (by simpa [add_assoc] using hsub)
  · intro n' w' p hp ih i hi hsmall hn hw hb
    subst n'; subst w'
    have hmi := iterBoundedMap hm i
    have hbp : FormulaFreeBound F p := by unfold FormulaFreeBound at *; rwa [freeVariables_exs hp.isUFormula] at hb
    have hle : i+1+p ≤ i+(^∃ p) := by
      have hh := add_le_add_left (succ_le_iff_lt.mpr (lt_exists p)) i
      simpa [add_assoc,add_comm,add_left_comm] using hh
    have hsmall' := lt_of_le_of_lt hle hsmall
    have hi' : i+1<B := lt_of_le_of_lt le_self_add hsmall'
    have hsub := ih (i+1) hi' hsmall' (by rw [add_assoc]) (by rw [iterW_succ]) hbp
    rw [iterS_succ] at hsub
    rw [sigmaFormulaCode_ex _ hp.isUFormula,sigmaFormulaCode_ex _ (hp.subst (hmi.2.1.qVec)).isUFormula]
    exact subExTrace hmi.1 (by simpa [add_assoc] using hsub)

theorem formulaSubstitutionTrace {s n m w F p : V} (hm : BoundedTermMap s n m w F) (hp : IsSemiformula ℒₒᵣ n p) (hb : FormulaFreeBound F p) :
    FSub s (sigmaFormulaCode n p) (sigmaFormulaCode m (subst ℒₒᵣ w p)) := by
  have h := subMotiveAll (B:=p+1) hm hp (w':=w)
  have h' := h 0 (by simp) (by simp) (by simp) (by simp) hb
  simpa using h'
end PeanisBridge.TraceFormulaSubstitution

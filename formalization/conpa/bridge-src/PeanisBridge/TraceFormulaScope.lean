import PeanisBridge.TraceFormulaScopeRules

namespace PeanisBridge.TraceFormulaScope
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceTermSyntax PeanisBridge.TraceFormulaSyntax PeanisBridge.TraceTermScope PeanisBridge.TraceFormulaScopeRules
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def FormulaFreeBound (m p : V) : Prop := ∀ x<freeVariables ℒₒᵣ p, x ∈ freeVariables ℒₒᵣ p → x<m
instance formulaFreeBoundDefinable {Γ : Polarity} : Γᴬ_[1]-Relation (FormulaFreeBound : V→V→Prop) := by unfold FormulaFreeBound; definability

theorem formulaFreeBoundOfMem {m p x : V} (h : FormulaFreeBound m p) (hx : x ∈ freeVariables ℒₒᵣ p) : x<m := h x (lt_of_mem hx) hx

theorem termBoundFromVector {m k v i : V} (hv : IsUTermVec ℒₒᵣ k v) (hi : i<k)
    (hb : ∀ x : V, x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v) → x<m) : FreeBound m v.[i] := by
  intro x _ hx; apply hb x
  rw [mem_listUnion_iff]; exact ⟨i,by simpa [len_termFreeVariablesVec hv] using hi,by rwa [nth_termFreeVariablesVec hv hi]⟩

theorem scopedRelCode (n m e k R v : V) (hR : (ℒₒᵣ).IsRel k R) (hv : IsSemitermVec ℒₒᵣ k n v)
    (hb : ∀ x : V, x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v) → x<m) : Scoped (n+m) e (relCode n R v) := by
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change Scoped (n+m) e (relCode n (eqIndex:V) v)
    simp [relCode]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hc := hv.nth (by norm_num : (1:V)<2)
    have hsa := scopeTermTrace n m _ ha (termBoundFromVector hv.isUTerm (by norm_num : (0:V)<2) hb)
    have hsc := scopeTermTrace n m _ hc (termBoundFromVector hv.isUTerm (by norm_num : (1:V)<2) hb)
    exact scopedEq (hasTermTrace n _ ha.isUTerm) (hasTermTrace n _ hc.isUTerm) hsa hsc
  · change Scoped (n+m) e (relCode n (ltIndex:V) v)
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn]
    have ha := hv.nth (by norm_num : (0:V)<2)
    have hc := hv.nth (by norm_num : (1:V)<2)
    have hba := freeBoundTermBShift ha.isUTerm (termBoundFromVector hv.isUTerm (by norm_num : (0:V)<2) hb)
    have hbc := freeBoundTermBShift hc.isUTerm (termBoundFromVector hv.isUTerm (by norm_num : (1:V)<2) hb)
    have hsa := scopeTermTrace (n+1) m _ ha.termBShift hba
    have hsc := scopeTermTrace (n+1) m _ hc.termBShift hbc
    have hd : n+1+m=n+m+1 := by ac_rfl
    rw [hd] at hsa hsc
    exact scopedLess (hasTermTrace (n+1) _ ha.isUTerm.termBShift) (hasTermTrace (n+1) _ hc.isUTerm.termBShift) hsa hsc

/-- Actual numerical Peanis formula scope for any model-internal Foundation
    semiformula whose free indices are bounded by m. Bound variables use n,
    free variables n+x, and number quantification increments scope by one. -/
theorem scopeFormulaTrace (n m e p : V) (hp : IsSemiformula ℒₒᵣ n p) (hb : FormulaFreeBound m p) :
    Scoped (n+m) e (sigmaFormulaCode n p) := by
  suffices ∀ (param n p : V), IsSemiformula ℒₒᵣ n p → param=n → FormulaFreeBound m p →
      Scoped (n+m) e (InverseFormulaCode.construction.result ℒₒᵣ param p) by
    exact this n n p hp rfl hb
  apply (InverseFormulaCode.construction (V:=V)).semiformula_result_induction
    (P:=fun param n p y=>param=n → FormulaFreeBound m p → Scoped (n+m) e y)
  · unfold FormulaFreeBound Scoped ScopeF forkV; definability
  · intro n param k R v hR hv heq hb; subst param
    exact scopedRelCode n m e k R v hR hv (fun x hx=>formulaFreeBoundOfMem hb (by rwa [freeVariables_rel hR hv.isUTerm]))
  · intro n param k R v hR hv heq hb; subst param
    exact scopedNeg (scopedRelCode n m e k R v hR hv (fun x hx=>formulaFreeBoundOfMem hb (by rwa [freeVariables_nrel hR hv.isUTerm])))
  · intro n param _ _; exact scopedImp (scopedBot _ _) (scopedBot _ _)
  · intro n param _ _; exact scopedBot _ _
  · intro n param p q hp hq ihp ihq heq hb
    have hbp : FormulaFreeBound m p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound m q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    exact scopedAnd (ihp heq hbp) (ihq heq hbq)
  · intro n param p q hp hq ihp ihq heq hb
    have hbp : FormulaFreeBound m p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound m q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    exact scopedOr (ihp heq hbp) (ihq heq hbq)
  · intro n param p hp ih heq hb; subst param
    have hbp : FormulaFreeBound m p := by
      unfold FormulaFreeBound at *; rwa [freeVariables_all hp.isUFormula] at hb
    have ih' : n+1=n+1 → FormulaFreeBound m p → Scoped ((n+1)+m) e (sigmaFormulaCode (n+1) p) := by
      simpa [InverseFormulaCode.construction,sigmaFormulaCode] using! ih
    have h := ih' rfl hbp
    have hd : n+1+m=n+m+1 := by ac_rfl
    rw [hd] at h
    change Scoped (n+m) e (sigmaFormulaCode n (^∀ p))
    rw [sigmaFormulaCode_all n hp.isUFormula]
    exact scopedAll h
  · intro n param p hp ih heq hb; subst param
    have hbp : FormulaFreeBound m p := by
      unfold FormulaFreeBound at *; rwa [freeVariables_exs hp.isUFormula] at hb
    have ih' : n+1=n+1 → FormulaFreeBound m p → Scoped ((n+1)+m) e (sigmaFormulaCode (n+1) p) := by
      simpa [InverseFormulaCode.construction,sigmaFormulaCode] using! ih
    have h := ih' rfl hbp
    have hd : n+1+m=n+m+1 := by ac_rfl
    rw [hd] at h
    change Scoped (n+m) e (sigmaFormulaCode n (^∃ p))
    rw [sigmaFormulaCode_ex n hp.isUFormula]
    exact scopedEx h
end PeanisBridge.TraceFormulaScope

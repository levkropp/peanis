import PeanisBridge.TraceReopenNum
namespace PeanisBridge.TraceReopenTerm
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement PeanisBridge.TraceReopenNum PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem reopenVar (k z : V) : ∃ y, HasAtom 2 y ∧ SubT (templateS k) (vCode z) y ∧ SubT (atVarS k) y (vCode z) := by
  obtain ⟨w,h₁,h₂⟩ := reopenNum k z
  exact ⟨vCode w,hasVar w,subVarTrace (templateSortAt k) (hasVar w) h₁,subVarTrace (atVarSortAt k) (hasVar z) h₂⟩

theorem reopenTerm (k n t : V) (ht : IsSemiterm ℒₒᵣ n t) : ∃ y, HasAtom 2 y ∧
    SubT (templateS k) (sigmaTermCode n t) y ∧ SubT (atVarS k) y (sigmaTermCode n t) := by
  have hs := templateSortAt k
  have ha := atVarSortAt k
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => rw [sigmaTermCode_bvar]; exact reopenVar k z
  | fvar x => rw [sigmaTermCode_fvar]; exact reopenVar k (n+x)
  | func c f v hF hv ih =>
    rcases isFunc_iff_LOR.mp hF with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v
      change ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n (^func 0 (zeroIndex:V) 0)) y ∧ SubT (atVarS k) y (sigmaTermCode n (^func 0 (zeroIndex:V) 0))
      rw [←qqZero_eq_qqFunc,sigmaTermCode_zero]
      exact ⟨zCode,hasZero,subZeroTrace hs,subZeroTrace ha⟩
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v
      change ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n (^func 0 (oneIndex:V) 0)) y ∧ SubT (atVarS k) y (sigmaTermCode n (^func 0 (oneIndex:V) 0))
      rw [←qqOne_eq_qqFunc,sigmaTermCode_one]
      exact ⟨oneCode,hasSucc hasZero,subSuccTrace hs hasZero hasZero (subZeroTrace hs),subSuccTrace ha hasZero hasZero (subZeroTrace ha)⟩
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have hta : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have htb : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      obtain ⟨a',hA,hA₁,hA₂⟩ := (by simpa using ih 0 (by norm_num : (0:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n a) y ∧ SubT (atVarS k) y (sigmaTermCode n a))
      obtain ⟨b',hB,hB₁,hB₂⟩ := (by simpa using ih 1 (by norm_num : (1:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n b) y ∧ SubT (atVarS k) y (sigmaTermCode n b))
      change ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n (a ^+ b)) y ∧ SubT (atVarS k) y (sigmaTermCode n (a ^+ b))
      rw [sigmaTermCode_add hta.isUTerm htb.isUTerm]
      exact ⟨addTerm a' b',hasAdd hA hB,subAddTrace hs (hasTermTrace _ _ hta.isUTerm) (hasTermTrace _ _ htb.isUTerm) hA hB hA₁ hB₁,
        subAddTrace ha hA hB (hasTermTrace _ _ hta.isUTerm) (hasTermTrace _ _ htb.isUTerm) hA₂ hB₂⟩
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have hta : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have htb : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      obtain ⟨a',hA,hA₁,hA₂⟩ := (by simpa using ih 0 (by norm_num : (0:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n a) y ∧ SubT (atVarS k) y (sigmaTermCode n a))
      obtain ⟨b',hB,hB₁,hB₂⟩ := (by simpa using ih 1 (by norm_num : (1:V)<2) : ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n b) y ∧ SubT (atVarS k) y (sigmaTermCode n b))
      change ∃ y : V, HasAtom 2 y ∧ SubT (templateS k) (sigmaTermCode n (a ^* b)) y ∧ SubT (atVarS k) y (sigmaTermCode n (a ^* b))
      rw [sigmaTermCode_mul hta.isUTerm htb.isUTerm]
      exact ⟨forkV 4 (forkV a' b'),hasMul hA hB,subMulTrace hs (hasTermTrace _ _ hta.isUTerm) (hasTermTrace _ _ htb.isUTerm) hA hB hA₁ hB₁,
        subMulTrace ha hA hB (hasTermTrace _ _ hta.isUTerm) (hasTermTrace _ _ htb.isUTerm) hA₂ hB₂⟩
end PeanisBridge.TraceReopenTerm

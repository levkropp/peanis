import PeanisBridge.TraceBaseMaps

namespace PeanisBridge.TraceIdentityMap
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceModelRelation PeanisBridge.TraceTermScope PeanisBridge.TraceTermSyntax PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The map may reclassify bound variables as free or conversely, but preserves
their flattened Peanis numerical index. Bound and source free variables are
tracked explicitly; this is definable even for nonstandard depths. -/
def IdentityTermMap (n m w F : V) : Prop :=
  IsSemitermVec ℒₒᵣ n m w ∧
  (∀ z<n, (∃ i, w.[z] = ^#i ∧ i=z) ∨ (∃ i, w.[z] = ^&i ∧ m+i=z)) ∧
  (∀ x<F, n+x=m+x)
instance identityTermMapDefinable : 𝚺ᴬ₁-Relation₄ (IdentityTermMap : V→V→V→V→Prop) := by
  unfold IdentityTermMap; definability

theorem identityTermCode {n m w F t : V} (hm : IdentityTermMap n m w F) (ht : IsSemiterm ℒₒᵣ n t) (hb : FreeBound F t) :
    sigmaTermCode n t = sigmaTermCode m (termSubst ℒₒᵣ w t) := by
  obtain ⟨hw,hz,hf⟩ := hm
  revert hb
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz' =>
    intro _; rw [sigmaTermCode_bvar,termSubst_bvar]
    rcases hz z hz' with ⟨i,e,rfl⟩ | ⟨i,e,h⟩
    · rw [e,sigmaTermCode_bvar]
    · rw [e,sigmaTermCode_fvar,h]
  | fvar x =>
    intro hb; rw [sigmaTermCode_fvar,termSubst_fvar,sigmaTermCode_fvar,hf x (freeBoundOfMem hb (by simp))]
  | func k f v hF hv ih =>
    intro hb
    rcases isFunc_iff_LOR.mp hF with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termSubst_func hF hv.isUTerm,termSubstVec_nil]
      change sigmaTermCode n (^func 0 (zeroIndex:V) 0) = sigmaTermCode m (^func 0 (zeroIndex:V) 0)
      rw [← qqZero_eq_qqFunc,sigmaTermCode_zero,sigmaTermCode_zero]
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termSubst_func hF hv.isUTerm,termSubstVec_nil]
      change sigmaTermCode n (^func 0 (oneIndex:V) 0) = sigmaTermCode m (^func 0 (oneIndex:V) 0)
      rw [← qqOne_eq_qqFunc,sigmaTermCode_one,sigmaTermCode_one]
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ea := ih 0 (by norm_num : (0:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (0:V)<2) hb)
      have eb := ih 1 (by norm_num : (1:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (1:V)<2) hb)
      have ha : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termSubst_func hF hv.isUTerm,termSubstVec_cons₂ ha.isUTerm hb'.isUTerm]
      change sigmaTermCode n (a ^+ b) = sigmaTermCode m (termSubst ℒₒᵣ w a ^+ termSubst ℒₒᵣ w b)
      rw [sigmaTermCode_add ha.isUTerm hb'.isUTerm,sigmaTermCode_add (hw.termSubst ha).isUTerm (hw.termSubst hb').isUTerm]
      rw [show sigmaTermCode n a = sigmaTermCode m (termSubst ℒₒᵣ w a) by simpa using ea,show sigmaTermCode n b = sigmaTermCode m (termSubst ℒₒᵣ w b) by simpa using eb]
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ea := ih 0 (by norm_num : (0:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (0:V)<2) hb)
      have eb := ih 1 (by norm_num : (1:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (1:V)<2) hb)
      have ha : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termSubst_func hF hv.isUTerm,termSubstVec_cons₂ ha.isUTerm hb'.isUTerm]
      change sigmaTermCode n (a ^* b) = sigmaTermCode m (termSubst ℒₒᵣ w a ^* termSubst ℒₒᵣ w b)
      rw [sigmaTermCode_mul ha.isUTerm hb'.isUTerm,sigmaTermCode_mul (hw.termSubst ha).isUTerm (hw.termSubst hb').isUTerm]
      rw [show sigmaTermCode n a = sigmaTermCode m (termSubst ℒₒᵣ w a) by simpa using ea,show sigmaTermCode n b = sigmaTermCode m (termSubst ℒₒᵣ w b) by simpa using eb]

theorem liftIdentityTermMap {n m w F : V} (hm : IdentityTermMap n m w F) :
    IdentityTermMap (n+1) (m+1) (qVec ℒₒᵣ w) F := by
  obtain ⟨hw,hb,hf⟩ := hm
  refine ⟨hw.qVec,?_,?_⟩
  · intro z hz; rcases zero_or_succ z with rfl | ⟨i,rfl⟩
    · exact Or.inl ⟨0,by simp [qVec],rfl⟩
    · have hi : i<n := by simpa using hz
      have he : (qVec ℒₒᵣ w).[i+1] = termBShift ℒₒᵣ w.[i] := by simp [qVec,hw.lh,nth_termBShiftVec hw.isUTerm hi]
      rcases hb i hi with ⟨j,h,rfl⟩ | ⟨j,h,e⟩
      · exact Or.inl ⟨j+1,by rw [he,h,termBShift_bvar],rfl⟩
      · exact Or.inr ⟨j,by rw [he,h,termBShift_fvar],by rw [show m+1+j=m+j+1 by ac_rfl,e]⟩
  · intro x hx
    rw [show n+1+x=n+x+1 by ac_rfl,show m+1+x=m+x+1 by ac_rfl,hf x hx]

theorem fvarIdentityMap (n : V) : IdentityTermMap n 0 (fvarVec n) 0 := by
  refine ⟨(PeanisBridge.TraceBaseMaps.fvarBoundedMap n).2.1,?_,?_⟩
  · intro i hi; exact Or.inr ⟨i,nth_fvarVec n i hi,by simp⟩
  · intro x hx
    have h : ¬x<0 := by simp
    exact False.elim (h hx)

end PeanisBridge.TraceIdentityMap

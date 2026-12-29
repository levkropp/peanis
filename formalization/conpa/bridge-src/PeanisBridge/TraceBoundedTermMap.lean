import PeanisBridge.TraceTermSubstitution

namespace PeanisBridge.TraceBoundedTermMap
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceTermUp PeanisBridge.TraceNumSub
open PeanisBridge.InverseTermCode PeanisBridge.TraceTermScope
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Bounded free indices make the entire numerical substitution-map relation Sigma-one. -/
def BoundedTermMap (s n m w F : V) : Prop :=
  HasAtom 7 s ∧ IsSemitermVec ℒₒᵣ n m w ∧
  (∀ z<n, Num s z (sigmaTermCode m w.[z])) ∧
  (∀ x<F, Num s (n+x) (forkV 0 (m+x)))
instance boundedTermMapDefinable : 𝚺ᴬ₁-Relation₅ (BoundedTermMap : V→V→V→V→V→Prop) := by
  unfold BoundedTermMap Num forkV; definability

theorem boundedTermSubstitutionTrace {s n m w t F : V} (hm : BoundedTermMap s n m w F) (ht : IsSemiterm ℒₒᵣ n t) (hfB : FreeBound F t) :
    SubT s (sigmaTermCode n t) (sigmaTermCode m (termSubst ℒₒᵣ w t)) := by
  obtain ⟨hs,hw,hb,hf⟩ := hm
  revert hfB
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    intro _; rw [sigmaTermCode_bvar,termSubst_bvar]
    exact subVarTrace hs (hasTermTrace m _ (hw.nth hz).isUTerm) (hb z hz)
  | fvar x =>
    intro hB; rw [sigmaTermCode_fvar,termSubst_fvar,sigmaTermCode_fvar]
    exact subVarTrace hs (hasVar (m+x)) (hf x (freeBoundOfMem hB (by simp)))
  | func k f v hF hv ih =>
    intro hB
    rcases isFunc_iff_LOR.mp hF with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termSubst_func hF hv.isUTerm,termSubstVec_nil]
      change SubT s (sigmaTermCode n (^func 0 (zeroIndex:V) 0)) (sigmaTermCode m (^func 0 (zeroIndex:V) 0))
      rw [← qqZero_eq_qqFunc,sigmaTermCode_zero,sigmaTermCode_zero]
      exact subZeroTrace hs
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; rw [termSubst_func hF hv.isUTerm,termSubstVec_nil]
      change SubT s (sigmaTermCode n (^func 0 (oneIndex:V) 0)) (sigmaTermCode m (^func 0 (oneIndex:V) 0))
      rw [← qqOne_eq_qqFunc,sigmaTermCode_one,sigmaTermCode_one]
      exact subSuccTrace hs hasZero hasZero (subZeroTrace hs)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have hsa := ih 0 (by norm_num : (0:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (0:V)<2) hB)
      have hsb := ih 1 (by norm_num : (1:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (1:V)<2) hB)
      have ha : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termSubst_func hF hv.isUTerm,termSubstVec_cons₂ ha.isUTerm hb'.isUTerm]
      change SubT s (sigmaTermCode n (a ^+ b)) (sigmaTermCode m (termSubst ℒₒᵣ w a ^+ termSubst ℒₒᵣ w b))
      rw [sigmaTermCode_add ha.isUTerm hb'.isUTerm,sigmaTermCode_add (hw.termSubst ha).isUTerm (hw.termSubst hb').isUTerm]
      exact subAddTrace hs (hasTermTrace n _ ha.isUTerm) (hasTermTrace n _ hb'.isUTerm) (hasTermTrace m _ (hw.termSubst ha).isUTerm) (hasTermTrace m _ (hw.termSubst hb').isUTerm) (by simpa using hsa) (by simpa using hsb)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have hsa := ih 0 (by norm_num : (0:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (0:V)<2) hB)
      have hsb := ih 1 (by norm_num : (1:V)<2) (freeBoundNth hF hv.isUTerm (by norm_num : (1:V)<2) hB)
      have ha : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (by norm_num : (0:V)<2)
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (by norm_num : (1:V)<2)
      rw [termSubst_func hF hv.isUTerm,termSubstVec_cons₂ ha.isUTerm hb'.isUTerm]
      change SubT s (sigmaTermCode n (a ^* b)) (sigmaTermCode m (termSubst ℒₒᵣ w a ^* termSubst ℒₒᵣ w b))
      rw [sigmaTermCode_mul ha.isUTerm hb'.isUTerm,sigmaTermCode_mul (hw.termSubst ha).isUTerm (hw.termSubst hb').isUTerm]
      exact subMulTrace hs (hasTermTrace n _ ha.isUTerm) (hasTermTrace n _ hb'.isUTerm) (hasTermTrace m _ (hw.termSubst ha).isUTerm) (hasTermTrace m _ (hw.termSubst hb').isUTerm) (by simpa using hsa) (by simpa using hsb)

theorem liftBoundedTermMap {s n m w F : V} (hm : BoundedTermMap s n m w F) : BoundedTermMap (forkV 5 s) (n+1) (m+1) (qVec ℒₒᵣ w) F := by
  obtain ⟨hs,hw,hb,hf⟩ := hm
  refine ⟨liftSort hs,hw.qVec,?_,?_⟩
  · intro z hz
    rcases zero_or_succ z with rfl | ⟨i,rfl⟩
    · have he : (qVec ℒₒᵣ w).[0] = (^#(0:V)) := by simp [qVec]
      rw [he,sigmaTermCode_bvar]; exact numLiftZero hs
    · have hi : i<n := by simpa using hz
      have he : (qVec ℒₒᵣ w).[i+1] = termBShift ℒₒᵣ w.[i] := by
        simp [qVec, hw.lh,nth_termBShiftVec hw.isUTerm hi]
      rw [he]
      have ht := (hw.nth hi).isUTerm
      exact numLiftSucc hs (hasTermTrace m _ ht) (hasTermTrace (m+1) _ ht.termBShift) (hb i hi) (termUpTrace m _ ht)
  · intro x hx
    have h := numLiftSucc hs (hasVar (m+x)) (hasVar (m+x+1)) (hf x hx) (subUpVar (m+x))
    have hn : n+1+x=n+x+1 := by ac_rfl
    have hm : m+1+x=m+x+1 := by ac_rfl
    rwa [←hn,←hm] at h
end PeanisBridge.TraceBoundedTermMap

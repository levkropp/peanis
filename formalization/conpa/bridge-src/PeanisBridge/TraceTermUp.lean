import PeanisBridge.TraceTermSubRules

namespace PeanisBridge.TraceTermUp
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules
open PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem subUpVar (i : V) : SubT 0 (forkV 0 i) (forkV 0 (i+1)) :=
  subVarTrace upSort (hasVar (i+1)) (numUp i)

/-- Under one more Peanis number binder, Foundation's bound-variable shift
    changes all translated Peanis indices by one, including free variables.
    This is an actual numerical r_subT upN witness over arbitrary model terms. -/
theorem termUpTrace (n t : V) (ht : IsUTerm ℒₒᵣ t) :
    SubT 0 (sigmaTermCode n t) (sigmaTermCode (n+1) (termBShift ℒₒᵣ t)) := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => rw [termBShift_bvar,sigmaTermCode_bvar,sigmaTermCode_bvar]; exact subUpVar z
  | fvar x =>
    rw [termBShift_fvar,sigmaTermCode_fvar,sigmaTermCode_fvar]
    have h : n+1+x=n+x+1 := by ac_rfl
    rw [h]; exact subUpVar (n+x)
  | func k f v hf hv ih =>
    rcases isFunc_iff_LOR.mp hf with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh.symm
      subst v
      rw [termBShift_func hf hv,termBShiftVec_nil]
      change SubT 0 (sigmaTermCode n (^func 0 (zeroIndex : V) 0)) (sigmaTermCode (n+1) (^func 0 (zeroIndex : V) 0))
      rw [← qqZero_eq_qqFunc,sigmaTermCode_zero,sigmaTermCode_zero]
      exact subZeroTrace upSort
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh.symm
      subst v
      rw [termBShift_func hf hv,termBShiftVec_nil]
      change SubT 0 (sigmaTermCode n (^func 0 (oneIndex : V) 0)) (sigmaTermCode (n+1) (^func 0 (oneIndex : V) 0))
      rw [← qqOne_eq_qqFunc,sigmaTermCode_one,sigmaTermCode_one]
      exact subSuccTrace upSort hasZero hasZero (subZeroTrace upSort)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
      have ha := ih 0 (by norm_num : (0:V)<2)
      have hb := ih 1 (by norm_num : (1:V)<2)
      have hab := IsUTermVec.mkSeq₂_iff.mp hv
      rw [termBShift_func hf hv,termBShiftVec_cons₂ hab.1 hab.2]
      change SubT 0 (sigmaTermCode n (a ^+ b)) (sigmaTermCode (n+1) (termBShift ℒₒᵣ a ^+ termBShift ℒₒᵣ b))
      rw [sigmaTermCode_add hab.1 hab.2,sigmaTermCode_add hab.1.termBShift hab.2.termBShift]
      exact subAddTrace upSort (hasTermTrace n _ hab.1) (hasTermTrace n _ hab.2)
        (hasTermTrace (n+1) _ hab.1.termBShift) (hasTermTrace (n+1) _ hab.2.termBShift) (by simpa using ha) (by simpa using hb)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
      have ha := ih 0 (by norm_num : (0:V)<2)
      have hb := ih 1 (by norm_num : (1:V)<2)
      have hab := IsUTermVec.mkSeq₂_iff.mp hv
      rw [termBShift_func hf hv,termBShiftVec_cons₂ hab.1 hab.2]
      change SubT 0 (sigmaTermCode n (a ^* b)) (sigmaTermCode (n+1) (termBShift ℒₒᵣ a ^* termBShift ℒₒᵣ b))
      rw [sigmaTermCode_mul hab.1 hab.2,sigmaTermCode_mul hab.1.termBShift hab.2.termBShift]
      exact subMulTrace upSort (hasTermTrace n _ hab.1) (hasTermTrace n _ hab.2)
        (hasTermTrace (n+1) _ hab.1.termBShift) (hasTermTrace (n+1) _ hab.2.termBShift) (by simpa using ha) (by simpa using hb)
end PeanisBridge.TraceTermUp

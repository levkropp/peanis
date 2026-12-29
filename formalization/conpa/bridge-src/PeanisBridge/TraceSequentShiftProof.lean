import PeanisBridge.TraceClosureShiftProof
namespace PeanisBridge.TraceSequentShiftProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropEntailment PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial PeanisBridge.TraceSequentInsert PeanisBridge.TraceSequentElim
open PeanisBridge.TraceClosureShiftFormula PeanisBridge.TraceClosureShiftFold PeanisBridge.TraceClosureShiftProof
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local instance sequentCodeDefinable : 𝚺ᴬ₁-Function₁ (sequentCode : V→V) := by unfold sequentCode; definability
local instance orCodeDefinable : 𝚺ᴬ₁-Function₂ (orCode : V→V→V) := orCode.defined.to_definable
local instance forkVDefinable : 𝚺ᴬ₁-Function₂ (forkV : V→V→V) := forkV.defined.to_definable

/-- The stage-zero fold is an actual PA-provable implication into the
exact Foundation shifted-set sequent. This accommodates changes in the
ordering of the internally coded finite set after the source shift. -/
theorem stageFoldZeroEntails {s : V} (hs : IsFormulaSet ℒₒᵣ s) (k : V) :
    ImpValid (stageFold s 0 k) (sequentCode (setShift ℒₒᵣ s)) := by
  have hss := hs.setShift
  have hf := sequentForm hss
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold ImpValid impCode; aesop (config := { terminal := true, maxRuleApplications := 300, maxRuleApplicationDepth := 100 }) (rule_sets := [Definability])
  | zero => simpa using botImplies hf
  | succ k ih =>
    rw [stageFold_succ]
    by_cases h : k∈s
    · have hk : IsSemiformula ℒₒᵣ 0 k := hs k h
      have hkf := paFormulaTrace 0 _ hk.shift.isUFormula
      have hmember := sequentMember hss (shift_mem_setShift h)
      rw [formulaStageZero hk]
      simpa [h] using orElim hkf (stageFoldForm hs 0 k) hf hmember ih
    · simpa [h] using ih

/-- The remaining actual rule of Foundation's coded derivation induction.
The output is an existential witness of actual Peanis PAEmptyValid,
constructed by closing and re-specializing every free variable. -/
theorem sequentShiftRule {s : V} (hs : IsFormulaSet ℒₒᵣ s)
    (h : ProvableCode (sequentCode s)) : ProvableCode (sequentCode (setShift ℒₒᵣ s)) :=
  provableMP (stageFoldForm hs 0 s) (sequentForm hs.setShift)
    (stageFoldZeroEntails hs s) (shiftedFoldProvable hs h)

end PeanisBridge.TraceSequentShiftProof


import PeanisBridge.TraceClosureShiftFormulaTrace
namespace PeanisBridge.TraceClosureShiftFold
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepMapAgreement PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropEntailment PeanisBridge.TraceSequentFold PeanisBridge.TraceFormulaScope
open PeanisBridge.TraceClosureShiftNum PeanisBridge.TraceClosureShiftTerm PeanisBridge.TraceClosureShiftTermTrace PeanisBridge.TraceClosureShiftFormula PeanisBridge.TraceClosureShiftFormulaTrace
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def stageFoldBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “y s m. y=0”
  succ := .mkSigma “y z i s m. (i ∈ s ∧ ∃ p, !formulaStageGraph p m i ∧
      ∃ f, !sigmaFormulaCodeGraph f 0 p ∧ !orGraph y f z) ∨ (¬ i ∈ s ∧ y=z)”

noncomputable def stageFoldConstruction : PR.Construction V stageFoldBlueprint where
  zero _ := 0
  succ v i z := if i∈v 0 then orCode (sigmaFormulaCode 0 (formulaStage (v 1) i)) z else z
  zero_defined := .mk fun v=>by simp [stageFoldBlueprint]
  succ_defined := .mk fun v=>by
    simp [stageFoldBlueprint,sigmaFormulaCode.defined.df,orCode.defined.df,formulaStage.defined.df]
    split_ifs <;> simp_all

noncomputable def stageFold (s m k : V) : V := stageFoldConstruction.result ![s,m] k
noncomputable def stageFoldGraph : 𝚺ᴬ₁.Semisentence 4 :=
  stageFoldBlueprint.resultDef.rew (Rew.subst ![#0,#3,#1,#2])
instance stageFold.defined : 𝚺ᴬ₁-Function₃ (stageFold : V→V→V→V) via stageFoldGraph := .mk fun v=>by
  simp [stageFoldGraph,stageFold,stageFoldConstruction.result_defined_iff ]
instance stageFold.definable : 𝚺ᴬ₁-Function₃ (stageFold : V→V→V→V) :=
  stageFold.defined.to_definable

@[simp] theorem stageFold_zero (s m : V) : stageFold s m 0=0 := by
  simp [stageFold,stageFoldConstruction]
@[simp] theorem stageFold_succ (s m k : V) :
    stageFold s m (k+1) = if k∈s then orCode (sigmaFormulaCode 0 (formulaStage m k)) (stageFold s m k) else stageFold s m k := by
  simp [stageFold,stageFoldConstruction]

theorem stageFoldForm {s : V} (hs : IsFormulaSet ℒₒᵣ s) (m k : V) :
    PAForm (stageFold s m k) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using (paBot (V:=V))
  | succ k ih =>
    rw [stageFold_succ]
    split_ifs with h
    · have hp : IsSemiformula ℒₒᵣ 0 k := hs k h
      exact paOr (paFormulaTrace 0 _ (formulaStageSemiformula m hp).isUFormula) ih
    · exact ih

/-- Actual specialization trace across the entire finite model sequent. -/
theorem stageFoldTrace {s : V} (hs : IsFormulaSet ℒₒᵣ s) (m k : V) :
    FSub (atShiftS (m+1) m) (stageFold s (m+1) k) (stageFold s m k) := by
  have hsort := atShiftSort (m+1) m
  induction k using ISigma1.sigma1_succ_induction with
  | hP => unfold atShiftS FSub SubF PeanisBridge.TraceStepEquality.vCode forkV; aesop (config := { terminal := true, maxRuleApplications := 300, maxRuleApplicationDepth := 100 }) (rule_sets := [Definability])
  | zero => simpa only [stageFold_zero] using subBotTrace hsort
  | succ k ih =>
    rw [stageFold_succ,stageFold_succ]
    by_cases h : k∈s
    · have hp : IsSemiformula ℒₒᵣ 0 k := hs k h
      have hsub := closureStageFormula (m:=m) hp
      rw [zero_add] at hsub
      simpa [h] using subOrTrace hsort hsub ih
    · simpa [h] using ih

def SequentFreeBound (s m : V) : Prop :=
  ∀ p<s, p∈s → FormulaFreeBound m p
instance sequentFreeBoundDefinable {Γ : Polarity} : Γᴬ_[1]-Relation (SequentFreeBound : V→V→Prop) := by
  unfold SequentFreeBound; definability

/-- Every internal finite sequent has a uniform finite free-index bound,
including nonstandard finite sequents. -/
theorem sequentFreeBoundExists (s : V) : ∃ m : V, SequentFreeBound s m := by
  suffices h : ∀ k : V, ∃ m : V, ∀ p<k, p∈s → FormulaFreeBound m p by
    exact h s
  intro k
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    refine ⟨0,?_⟩
    intro p hp; exact False.elim (not_lt_zero hp)
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+freeVariables ℒₒᵣ k,?_⟩
    intro p hp hmem x hx hxmem
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with hlt | heq
    · exact lt_of_lt_of_le (hm p hlt hmem x hx hxmem) le_self_add
    · subst p; exact lt_of_lt_of_le hx (by rw [add_comm]; exact le_self_add)

theorem stageFoldIdentity {s m : V} (hs : IsFormulaSet ℒₒᵣ s)
    (hb : SequentFreeBound s m) (k : V) : stageFold s m k=seqAcc s k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih =>
    rw [stageFold_succ,seqAcc_succ,ih]
    by_cases h : k∈s
    · have hk : IsSemiformula ℒₒᵣ 0 k := hs k h
      rw [formulaStageIdentity hk (hb k (lt_of_mem h) h)]
    · simp [h]

end
end PeanisBridge.TraceClosureShiftFold


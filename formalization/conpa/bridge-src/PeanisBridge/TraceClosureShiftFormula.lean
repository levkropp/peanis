import PeanisBridge.TraceClosureShiftTermTrace
namespace PeanisBridge.TraceClosureShiftFormula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceClosureShiftNum PeanisBridge.TraceClosureShiftTerm PeanisBridge.TraceFormulaScope
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def formulaStageBlueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. ∃ v', !termStageVecGraph v' param k v ∧ !qqRelDef y k R v'”
  nrel := .mkSigma “y param k R v. ∃ v', !termStageVecGraph v' param k v ∧ !qqNRelDef y k R v'”
  verum := .mkSigma “y param. !qqVerumDef y”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p1 p2 y1 y2. !qqAndDef y y1 y2”
  or := .mkSigma “y param p1 p2 y1 y2. !qqOrDef y y1 y2”
  all := .mkSigma “y param p1 ys. ∃ y1, !nthDef y1 ys 0 ∧ !qqAllDef y y1”
  exs := .mkSigma “y param p1 ys. ∃ y1, !nthDef y1 ys 0 ∧ !qqExsDef y y1”

noncomputable def formulaStageConstruction : UformulaRec1.Construction V formulaStageBlueprint where
  rel param k R v := ^rel k R (termStageVec param k v)
  nrel param k R v := ^nrel k R (termStageVec param k v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and {_} := fun _ _ y1 y2 ↦ y1 ^⋏ y2
  or {_} := fun _ _ y1 y2 ↦ y1 ^⋎ y2
  all {_} := fun _ ys ↦ ^∀ ys.[0]
  exs {_} := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v=>by simp [formulaStageBlueprint]
  nrel_defined := .mk fun v=>by simp [formulaStageBlueprint]
  verum_defined := .mk fun v=>by simp [formulaStageBlueprint]
  falsum_defined := .mk fun v=>by simp [formulaStageBlueprint]
  and_defined := .mk fun v=>by simp [formulaStageBlueprint]
  or_defined := .mk fun v=>by simp [formulaStageBlueprint]
  all_defined := .mk fun v=>by simp [formulaStageBlueprint]
  exs_defined := .mk fun v=>by simp [formulaStageBlueprint]

noncomputable def formulaStage (m p : V) : V := formulaStageConstruction.result ℒₒᵣ m p
noncomputable def formulaStageGraph : 𝚺ᴬ₁.Semisentence 3 := formulaStageBlueprint.result ℒₒᵣ
instance formulaStage.defined : 𝚺ᴬ₁-Function₂ (formulaStage : V→V→V) via formulaStageGraph := .mk fun v=>by
  simpa [formulaStageGraph,formulaStage] using (formulaStageConstruction (V:=V)).result_defined.defined v
instance formulaStage.definable : 𝚫ᴬ₁-Function₂ (formulaStage : V→V→V) :=
  formulaStage.defined.graph_delta.to_definable

@[simp] theorem formulaStage_rel {m k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    formulaStage m (^relk R v) = ^relk R (termStageVec m k v) := by
  simp [formulaStage,hR,hv,formulaStageConstruction]
@[simp] theorem formulaStage_nrel {m k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    formulaStage m (^nrelk R v) = ^nrelk R (termStageVec m k v) := by
  simp [formulaStage,hR,hv,formulaStageConstruction]
@[simp] theorem formulaStage_verum (m : V) : formulaStage m (^⊤:V)=^⊤ := by
  simp [formulaStage,formulaStageConstruction]
@[simp] theorem formulaStage_falsum (m : V) : formulaStage m (^⊥:V)=^⊥ := by
  simp [formulaStage,formulaStageConstruction]
@[simp] theorem formulaStage_and {m p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    formulaStage m (p ^⋏ q) = formulaStage m p ^⋏ formulaStage m q := by
  simp [formulaStage,hp,hq,formulaStageConstruction]
@[simp] theorem formulaStage_or {m p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    formulaStage m (p ^⋎ q) = formulaStage m p ^⋎ formulaStage m q := by
  simp [formulaStage,hp,hq,formulaStageConstruction]
@[simp] theorem formulaStage_all {m p : V} (hp : IsUFormula ℒₒᵣ p) :
    formulaStage m (^∀ p) = ^∀ (formulaStage m p) := by simp [formulaStage,hp,formulaStageConstruction]
@[simp] theorem formulaStage_exs {m p : V} (hp : IsUFormula ℒₒᵣ p) :
    formulaStage m (^∃ p) = ^∃ (formulaStage m p) := by simp [formulaStage,hp,formulaStageConstruction]

@[simp] theorem formulaStageSemiformula (m : V) {n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    IsSemiformula ℒₒᵣ n (formulaStage m p) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv => simp [hR,hv.isUTerm,termStageSemitermVec m hv]
  | nrel n k R v hR hv => simp [hR,hv.isUTerm,termStageSemitermVec m hv]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq => simp [hp.isUFormula,hq.isUFormula,ihp,ihq]
  | or n p q hp hq ihp ihq => simp [hp.isUFormula,hq.isUFormula,ihp,ihq]
  | all n p hp ih => simp [hp.isUFormula,ih]
  | exs n p hp ih => simp [hp.isUFormula,ih]

theorem termStageVecZero {n k v : V} (hv : IsSemitermVec ℒₒᵣ k n v) :
    termStageVec 0 k v = termShiftVec ℒₒᵣ k v := by
  apply nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm])
  intro i hi
  rw [termStageVec_nth hv.isUTerm hi,nth_termShiftVec hv.isUTerm hi,termStageZero (hv.nth hi)]

theorem formulaStageZero {n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    formulaStage 0 p = shift ℒₒᵣ p := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hr hv => simp [hr,hv.isUTerm,termStageVecZero hv]
  | nrel n k R v hr hv => simp [hr,hv.isUTerm,termStageVecZero hv]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq => simp [hp.isUFormula,hq.isUFormula,ihp,ihq]
  | or n p q hp hq ihp ihq => simp [hp.isUFormula,hq.isUFormula,ihp,ihq]
  | all n p hp ih => simp [hp.isUFormula,ih]
  | exs n p hp ih => simp [hp.isUFormula,ih]

theorem termStageVecIdentity {m n k v : V} (hv : IsSemitermVec ℒₒᵣ k n v)
    (hb : ∀ x : V, x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v) → x<m) :
    termStageVec m k v=v := by
  apply nth_ext' k (by simp [hv.isUTerm]) hv.lh
  intro i hi
  rw [termStageVec_nth hv.isUTerm hi]
  exact termStageIdentity (hv.nth hi) (termBoundFromVector hv.isUTerm hi hb)

theorem formulaStageIdentity {m n p : V} (hp : IsSemiformula ℒₒᵣ n p) (hb : FormulaFreeBound m p) :
    formulaStage m p=p := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hr hv =>
    rw [formulaStage_rel hr hv.isUTerm,termStageVecIdentity hv
      (fun x hx => formulaFreeBoundOfMem hb (by rwa [freeVariables_rel hr hv.isUTerm]))]
  | nrel n k R v hr hv =>
    rw [formulaStage_nrel hr hv.isUTerm,termStageVecIdentity hv
      (fun x hx => formulaFreeBoundOfMem hb (by rwa [freeVariables_nrel hr hv.isUTerm]))]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    have hbp : FormulaFreeBound m p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound m q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_and hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    rw [formulaStage_and hp.isUFormula hq.isUFormula,ihp hbp,ihq hbq]
  | or n p q hp hq ihp ihq =>
    have hbp : FormulaFreeBound m p := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inl hx)
    have hbq : FormulaFreeBound m q := by
      intro x _ hx; apply formulaFreeBoundOfMem hb
      rw [freeVariables_or hp.isUFormula hq.isUFormula]; exact mem_cup_iff.mpr (Or.inr hx)
    rw [formulaStage_or hp.isUFormula hq.isUFormula,ihp hbp,ihq hbq]
  | all n p hp ih =>
    have hbp : FormulaFreeBound m p := by
      unfold FormulaFreeBound at *; rwa [freeVariables_all hp.isUFormula] at hb
    rw [formulaStage_all hp.isUFormula,ih hbp]
  | exs n p hp ih =>
    have hbp : FormulaFreeBound m p := by
      unfold FormulaFreeBound at *; rwa [freeVariables_exs hp.isUFormula] at hb
    rw [formulaStage_exs hp.isUFormula,ih hbp]

end PeanisBridge.TraceClosureShiftFormula


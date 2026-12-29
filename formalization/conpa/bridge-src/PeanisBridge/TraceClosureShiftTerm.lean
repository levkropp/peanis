import PeanisBridge.TraceClosureShiftNum
namespace PeanisBridge.TraceClosureShiftTerm
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceTermUp PeanisBridge.TraceLiftIteration PeanisBridge.TraceStepEquality PeanisBridge.TraceStepMapAgreement PeanisBridge.InverseTermCode PeanisBridge.TraceClosureShiftNum PeanisBridge.TraceTermScope
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def termStageBlueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z m. !qqBvarDef y z”
  fvar := .mkSigma “y x m. (x<m → !qqFvarDef y x) ∧ (¬ x<m → !qqFvarDef y (x+m+1))”
  func := .mkSigma “y k f v v' m. !qqFuncDef y k f v'”

noncomputable def termStageConstruction : Language.TermRec.Construction V termStageBlueprint where
  bvar _ z := ^#z
  fvar p x := ^&(closureIndex (p 0) x)
  func _ k f _ v' := ^func k f v'
  bvar_defined := .mk fun v=>by simp [termStageBlueprint]
  fvar_defined := .mk fun v=>by
    by_cases h : v 1<v 2 <;> simp [termStageBlueprint,closureIndex,h]
  func_defined := .mk fun v=>by simp [termStageBlueprint]

noncomputable def termStage (m t : V) : V := termStageConstruction.result ℒₒᵣ ![m] t
noncomputable def termStageVec (m k v : V) : V := termStageConstruction.resultVec ℒₒᵣ ![m] k v
noncomputable def termStageGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (termStageBlueprint.result ℒₒᵣ).rew (Rew.subst ![#0,#2,#1])
noncomputable def termStageVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (termStageBlueprint.resultVec ℒₒᵣ).rew (Rew.subst ![#0,#2,#3,#1])

instance termStage.defined : 𝚺ᴬ₁-Function₂ (termStage : V→V→V) via termStageGraph := .mk fun v => by
  simpa [termStageGraph,termStage,Matrix.constant_eq_singleton,Matrix.comp_vecCons']
    using termStageConstruction.result_defined.defined ![v 0,v 2,v 1]
instance termStage.definable : 𝚫ᴬ₁-Function₂ (termStage : V→V→V) :=
  termStage.defined.graph_delta.to_definable
instance termStageVec.defined : 𝚺ᴬ₁-Function₃ (termStageVec : V→V→V→V) via termStageVecGraph := .mk fun v => by
  simpa [termStageVecGraph,termStageVec,Matrix.constant_eq_singleton,Matrix.comp_vecCons']
    using termStageConstruction.resultVec_defined (L:=ℒₒᵣ).defined ![v 0,v 2,v 3,v 1]
instance termStageVec.definable : 𝚫ᴬ₁-Function₃ (termStageVec : V→V→V→V) :=
  termStageVec.defined.graph_delta.to_definable

@[simp] theorem termStage_bvar (m z : V) : termStage m ^#z = ^#z := by
  simp [termStage,termStageConstruction]
@[simp] theorem termStage_fvar (m x : V) : termStage m ^&x = ^&(closureIndex m x) := by
  simp [termStage,termStageConstruction]
@[simp] theorem termStage_func {m k f v : V} (hf : (ℒₒᵣ).IsFunc k f) (hv : IsUTermVec ℒₒᵣ k v) :
    termStage m (^func k f v) = ^func k f (termStageVec m k v) := by
  simp [termStage,termStageVec,termStageConstruction,hf,hv]
@[simp] theorem termStageVec_len {m k v : V} (hv : IsUTermVec ℒₒᵣ k v) : len (termStageVec m k v)=k :=
  termStageConstruction.resultVec_lh ℒₒᵣ _ hv
@[simp] theorem termStageVec_nth {m k v i : V} (hv : IsUTermVec ℒₒᵣ k v) (hi : i<k) :
    (termStageVec m k v).[i]=termStage m v.[i] :=
  termStageConstruction.nth_resultVec ℒₒᵣ _ hv hi
@[simp] theorem termStageVec_nil (m : V) : termStageVec m 0 0=0 :=
  termStageConstruction.resultVec_nil ℒₒᵣ ![m]
theorem termStageVec_cons {m k t ts : V} (ht : IsUTerm ℒₒᵣ t) (hts : IsUTermVec ℒₒᵣ k ts) :
    termStageVec m (k+1) (t ∷ ts) = termStage m t ∷ termStageVec m k ts :=
  termStageConstruction.resultVec_cons ℒₒᵣ ![m] hts ht
@[simp] theorem termStageVec_cons₁ {m t : V} (ht : IsUTerm ℒₒᵣ t) :
    termStageVec m 1 (?[t]:V) = ?[termStage m t] := by
  rw [show (1:V)=0+1 by simp,termStageVec_cons] <;> simp [*]
@[simp] theorem termStageVec_cons₂ {m a b : V} (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termStageVec m 2 (?[a,b]:V) = ?[termStage m a,termStage m b] := by
  rw [show (2:V)=0+1+1 by simp [one_add_one_eq_two],termStageVec_cons] <;> simp [ha,hb]

@[simp] theorem termStageSemiterm (m : V) {n t : V} (ht : IsSemiterm ℒₒᵣ n t) :
    IsSemiterm ℒₒᵣ n (termStage m t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | func k f v hf hv ih =>
    simp only [hf,hv.isUTerm,termStage_func,IsSemiterm.func,true_and]
    refine IsSemitermVec.iff.mpr ⟨?_,?_⟩
    · simp [hv.isUTerm]
    · intro i hi; rw [termStageVec_nth hv.isUTerm hi]; exact ih i hi
  | _ => simp_all

@[simp] theorem termStageSemitermVec (m : V) {k n v : V} (hv : IsSemitermVec ℒₒᵣ k n v) :
    IsSemitermVec ℒₒᵣ k n (termStageVec m k v) :=
  IsSemitermVec.iff.mpr ⟨by simp [hv.isUTerm],fun i hi=>by
    rw [termStageVec_nth hv.isUTerm hi]; exact termStageSemiterm m (hv.nth hi)⟩

theorem termStageZero {n t : V} (ht : IsSemiterm ℒₒᵣ n t) : termStage 0 t = termShift ℒₒᵣ t := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | func k f v hf hv ih =>
    rw [termStage_func hf hv.isUTerm,termShift_func hf hv.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [termStageVec_nth hv.isUTerm hi,nth_termShiftVec hv.isUTerm hi,ih i hi]
  | _ => simp [closureIndex]

theorem termStageIdentity {m n t : V} (ht : IsSemiterm ℒₒᵣ n t) (hb : FreeBound m t) :
    termStage m t=t := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simp
  | fvar x =>
    have hx : x<m := freeBoundOfMem hb (by simp)
    simp [closureIndex,hx]
  | func k f v hf hv ih =>
    rw [termStage_func hf hv.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hv.isUTerm]) hv.lh
    intro i hi
    rw [termStageVec_nth hv.isUTerm hi]
    exact ih i hi (freeBoundNth hf hv.isUTerm hi hb)

end PeanisBridge.TraceClosureShiftTerm


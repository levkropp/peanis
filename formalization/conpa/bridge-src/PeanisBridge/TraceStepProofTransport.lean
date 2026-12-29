import PeanisBridge.TraceStepFormulaAgreement
namespace PeanisBridge.TraceStepProofTransport
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TraceIndProof PeanisBridge.TracePAFormula PeanisBridge.TraceStepEquality PeanisBridge.TraceStepTemplate PeanisBridge.TraceStepFormulaAgreement PeanisBridge.TraceFormulaScope PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The very same fixed explicit arithmetic proof works in any checked
context: no host weakening or unverified proof-code transformation. -/
theorem stepBodyContext {g : V} (hg : HasAtom 6 g) : PAContextChecks g (stepEq (vCode 0)) stepBodyProof := by
  have hv : HasAtom (2:V) (vCode 0) := hasVar 0
  have hz : HasAtom (2:V) zCode := hasZero
  have ho : HasAtom (2:V) oneCode := hasSucc hz
  have hs := hasAdd hv hz
  have hd := lawSort (addZeroLawSort hv)
  have he := lawSort (addSuccLawSort hv hz)
  have htemplate : PAForm (replacementTemplate : V) := paEq (hasAdd (hasVar 1) ho) (hasSucc hv)
  have heq := paEq hs hv
  have hde := paLaw hg heq.1 (addZeroLawSort hv) (addZeroLawClaim hv)
  have hbefore := paEq (hasAdd hv ho) (hasSucc hs)
  have hre := paLaw hg hbefore.1 (addSuccLawSort hv hz) (addSuccLawClaim hv hz)
  exact paSubst hg htemplate hs hv hd he (replacementTrace hs) (replacementTrace hv) hde hre

noncomputable def plusBody (p : V) : V := sigmaFormulaCode 1 (subst ℒₒᵣ ?[(foundationPlus : V)] p)
noncomputable def stepTransportProof (p : V) : V :=
  forkV 3 (proofSubst (sigmaFormulaCode 2 (template p)) (addTerm (vCode 0) oneCode) (succTerm (vCode 0)) stepBodyProof (forkV 1 0))

theorem plusBodyForm {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : PAForm (plusBody p) :=
  paFormulaTrace 1 _ (hp.subst (IsSemitermVec.singleton.mpr plusTerm)).isUFormula

theorem stepTransport {p F : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hb : FormulaFreeBound F (template p)) :
    ∃ y : V, PAForm y ∧ FSub (forkV 4 0) (sigmaFormulaCode 1 p) y ∧
      PAEmptyValid (impCode (plusBody p) y) (stepTransportProof p) := by
  obtain ⟨y,hy,hstep,hsubst⟩ := stepFormulaAgreement hp
  have hplus : PAForm (plusBody p) := plusBodyForm hp
  have htemplate : PAForm (sigmaFormulaCode 2 (template p)) := paFormulaTrace 2 _ (templateSort hp).isUFormula
  let g := ctxCons (plusBody p) 0
  have hg : HasAtom 6 g := ctxConsSort emptyCtx hplus.1
  have hm : HasAtom 18 (forkV (plusBody p) g) := contextHead emptyCtx hplus.1
  have hHyp := paHyp hg hplus.1 hm
  have ht : HasAtom (2:V) (addTerm (vCode 0) oneCode) := hasAdd (hasVar 0) (hasSucc hasZero)
  have hu : HasAtom (2:V) (succTerm (vCode 0)) := hasSucc (hasVar 0)
  have heq := stepBodyContext hg
  have hd := (stepBodyValid (V:=V)).2.1
  have htr := paSubst hg htemplate ht hu hd proofHypSort (plusTemplateTrace hp hb) hsubst heq hHyp
  have htrSort := substSort htemplate.1 ht hu hd proofHypSort
  have hall := paIntro emptyCtx hplus hy.1 htrSort htr
  refine ⟨y,hy,hstep,paImp hplus hy,introSort htrSort,?_⟩
  simpa [PAEmptyChecks,PAContextChecks,stepTransportProof,forkV] using hall
end PeanisBridge.TraceStepProofTransport

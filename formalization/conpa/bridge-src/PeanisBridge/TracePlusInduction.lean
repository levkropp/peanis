import PeanisBridge.TraceStepUniversal
namespace PeanisBridge.TracePlusInduction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TraceIndProof PeanisBridge.TracePAFormula PeanisBridge.TraceStepEquality PeanisBridge.TraceStepTemplate PeanisBridge.TraceStepUniversal PeanisBridge.TraceBaseMaps PeanisBridge.TraceFormulaScope PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def hypProof : V := forkV 1 0
def compIndCode (a b c d : V) : V := impCode (impCode a (impCode b c)) (impCode (impCode d b) (impCode a (impCode d c)))
def compIndProof (a b d : V) : V := forkV 3 (forkV 3 (forkV 3 (forkV 3
  (proofApp b (proofApp a hypProof hypProof) (proofApp d hypProof hypProof)))))

theorem compIndValid {a b c d : V} (ha : PAForm a) (hb : PAForm b) (hc : PAForm c) (hd : PAForm d) : PAEmptyValid (compIndCode a b c d) (compIndProof a b d) := by
  have hI := paImp ha (paImp hb hc)
  have hT := paImp hd hb
  let g1 := ctxCons (impCode a (impCode b c)) 0
  let g2 := ctxCons (impCode d b) g1
  let g3 := ctxCons a g2
  let g4 := ctxCons d g3
  have hg1 : HasAtom 6 g1 := ctxConsSort emptyCtx hI.1
  have hg2 : HasAtom 6 g2 := ctxConsSort hg1 hT.1
  have hg3 : HasAtom 6 g3 := ctxConsSort hg2 ha.1
  have hg4 : HasAtom 6 g4 := ctxConsSort hg3 hd.1
  have mI1 := contextHead (emptyCtx (V:=V)) hI.1
  have mI2 := contextTail hg1 hI.1 hT.1 mI1
  have mI3 := contextTail hg2 hI.1 ha.1 mI2
  have mI4 := contextTail hg3 hI.1 hd.1 mI3
  have mT2 := contextHead hg1 hT.1
  have mT3 := contextTail hg2 hT.1 ha.1 mT2
  have mT4 := contextTail hg3 hT.1 hd.1 mT3
  have mA3 := contextHead hg2 ha.1
  have mA4 := contextTail hg3 ha.1 hd.1 mA3
  have mD4 := contextHead hg3 hd.1
  have hI4 := paHyp hg4 hI.1 mI4
  have hT4 := paHyp hg4 hT.1 mT4
  have hA4 := paHyp hg4 ha.1 mA4
  have hD4 := paHyp hg4 hd.1 mD4
  have hB := paApp hg4 hd hb.1 proofHypSort proofHypSort hT4 hD4
  have hBC := paApp hg4 ha (paImp hb hc).1 proofHypSort proofHypSort hI4 hA4
  have hBSort := appSort hd.1 proofHypSort (proofHypSort (V:=V))
  have hBCSort := appSort ha.1 proofHypSort (proofHypSort (V:=V))
  have hC := paApp hg4 hb hc.1 hBCSort hBSort hBC hB
  have hCSort := appSort hb.1 hBCSort hBSort
  have hDC := paIntro hg3 hd hc.1 hCSort hC
  have hDCSort := introSort hCSort
  have hADC := paIntro hg2 ha (paImp hd hc).1 hDCSort hDC
  have hADCSort := introSort hDCSort
  have hTADC := paIntro hg1 hT (paImp ha (paImp hd hc)).1 hADCSort hADC
  have hTADCSort := introSort hADCSort
  have hFinal := paIntro emptyCtx hI (paImp hT (paImp ha (paImp hd hc))).1 hTADCSort hTADC
  refine ⟨paImp hI (paImp hT (paImp ha (paImp hd hc))),introSort hTADCSort,?_⟩
  simpa only [PAEmptyChecks,PAContextChecks,compIndCode,compIndProof,hypProof,show forkV (0:V) 0=0 by simp [forkV]] using hFinal

theorem emptyApp {p q d e : V} (hp : PAForm p) (hq : PAForm q) (h : PAEmptyValid (impCode p q) d) (he : PAEmptyValid p e) : PAEmptyValid q (proofApp p d e) := by
  have hd : PAContextChecks (0:V) (impCode p q) d := by simpa [PAEmptyChecks,PAContextChecks,forkV] using h.2.2
  have hce : PAContextChecks (0:V) p e := by simpa [PAEmptyChecks,PAContextChecks,forkV] using he.2.2
  have h' := paApp emptyCtx hp hq.1 h.2.1 he.2.1 hd hce
  refine ⟨hq,appSort hp.1 h.2.1 he.2.1,?_⟩
  simpa [PAEmptyChecks,PAContextChecks,forkV] using h'

noncomputable def zeroBody (p : V) : V := sigmaFormulaCode 0 (subst ℒₒᵣ ?[(𝟎:V)] p)

theorem zeroBodyForm {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : PAForm (zeroBody p) := by
  have h₀ : IsSemiterm ℒₒᵣ 0 (𝟎:V) := by rw [Arithmetic.qqZero_eq_qqFunc]; simp
  exact paFormulaTrace 0 _ (hp.subst (IsSemitermVec.singleton.mpr h₀)).isUFormula

theorem zeroBodyTrace {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : FSub (forkV 2 (zCode : V)) (sigmaFormulaCode 1 p) (zeroBody p) := by
  have h₀ : IsSemiterm ℒₒᵣ 0 (𝟎:V) := by rw [Arithmetic.qqZero_eq_qqFunc]; simp
  simpa [zeroBody,zCode,sigmaTermCode_zero] using specializeFormulaTrace h₀ hp (freeBoundSelf p)

noncomputable def plusIndCode (p : V) : V := impCode (zeroBody p) (impCode (stepAssumption p) (allCode (sigmaFormulaCode 1 p)))

theorem plusIndValid {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : ∃ d : V, PAEmptyValid (plusIndCode p) d := by
  obtain ⟨y,hy,hstep,hT⟩ := universalStepTransport hp
  have hP : PAForm (sigmaFormulaCode 1 p) := paFormulaTrace 1 _ hp.isUFormula
  have hA := zeroBodyForm hp
  have hB := paAll (paImp hP hy)
  have hC := paAll hP
  have hD := stepAssumptionForm hp
  have hI := indAxiom hP hA hy (zeroBodyTrace hp) hstep
  have hcomp := compIndValid hA hB hC hD
  have hcomp' := emptyApp (paImp hA (paImp hB hC)) (paImp (paImp hD hB) (paImp hA (paImp hD hC))) hcomp hI
  have hout := emptyApp (paImp hD hB) (paImp hA (paImp hD hC)) hcomp' hT
  exact ⟨_,hout⟩
end PeanisBridge.TracePlusInduction

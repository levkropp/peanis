import PeanisBridge.TraceReopenFormula
namespace PeanisBridge.TraceQuantifierLogic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TraceContextGen PeanisBridge.TracePlusInduction PeanisBridge.TraceReopenFormula PeanisBridge.TraceStepEquality PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem reopenImp {p p' q q' : V} (hp : Reopenable p p') (hq : Reopenable q q') : Reopenable (impCode p q) (impCode p' q') :=
  ⟨paImp hp.1 hq.1,paImp hp.2.1 hq.2.1,subImpTrace (liftSort upSort) hp.2.2.1 hq.2.2.1,subImpTrace (atSort (hasVar 0)) hp.2.2.2 hq.2.2.2⟩

def forallDistCode (p q : V) : V := impCode (allCode (impCode p q)) (impCode (allCode p) (allCode q))
def forallDistProof (p p' q' : V) : V := forkV 3 (forkV 3 (forkV 6 (proofApp p (proofSpec (impCode p' q') (vCode 0) hypProof) (proofSpec p' (vCode 0) hypProof))))

theorem forallDist {p p' q q' : V} (hp : Reopenable p p') (hq : Reopenable q q') : PAEmptyValid (forallDistCode p q) (forallDistProof p p' q') := by
  have hImp := reopenImp hp hq
  have hP := paAll hp.1
  have hI := paAll hImp.1
  have hP' := paAll hp.2.1
  have hI' := paAll hImp.2.1
  let g1 := ctxCons (allCode (impCode p q)) 0
  let g2 := ctxCons (allCode p) g1
  let h1 := ctxCons (allCode (impCode p' q')) 0
  let h2 := ctxCons (allCode p') h1
  have hg1 : HasAtom 6 g1 := ctxConsSort emptyCtx hI.1
  have hg2 : HasAtom 6 g2 := ctxConsSort hg1 hP.1
  have hh1 : HasAtom 6 h1 := ctxConsSort emptyCtx hI'.1
  have hh2 : HasAtom 6 h2 := ctxConsSort hh1 hP'.1
  have hmap1 := ctxMapCons upSort (emptyCtx (V:=V)) emptyCtx (subAllTrace upSort hImp.2.2.1) (ctxMapNil upSort)
  have hmap2 := ctxMapCons upSort hg1 hh1 (subAllTrace upSort hp.2.2.1) hmap1
  have hmemI1 := contextHead (emptyCtx (V:=V)) hI'.1
  have hmemI2 := contextTail hh1 hI'.1 hP'.1 hmemI1
  have hmemP2 := contextHead hh1 hP'.1
  have hHypI := paHyp hh2 hI'.1 hmemI2
  have hHypP := paHyp hh2 hP'.1 hmemP2
  have hv : HasAtom (2:V) (vCode 0) := hasVar 0
  have hSpecI := paSpec hh2 hImp.2.1 hv proofHypSort hImp.2.2.2 hHypI
  have hSpecP := paSpec hh2 hp.2.1 hv proofHypSort hp.2.2.2 hHypP
  have hSpecISort := specSort hImp.2.1.1 hv (proofHypSort (V:=V))
  have hSpecPSort := specSort hp.2.1.1 hv (proofHypSort (V:=V))
  have hQ := paApp hh2 hp.1 hq.1.1 hSpecISort hSpecPSort hSpecI hSpecP
  have hQSort := appSort hp.1.1 hSpecISort hSpecPSort
  have hAllQ := paGenContext hg2 hh2 hq.1.1 hQSort hmap2 hQ
  have hAllQSort := genSort hQSort
  have hPAllQ := paIntro hg1 hP (paAll hq.1).1 hAllQSort hAllQ
  have hPAllQSort := introSort hAllQSort
  have hFinal := paIntro emptyCtx hI (paImp hP (paAll hq.1)).1 hPAllQSort hPAllQ
  refine ⟨paImp hI (paImp hP (paAll hq.1)),introSort hPAllQSort,?_⟩
  simpa only [PAEmptyChecks,PAContextChecks,forallDistCode,forallDistProof,hypProof,show forkV (0:V) 0=0 by simp [forkV]] using hFinal

theorem forallMono {p p' q q' d : V} (hp : Reopenable p p') (hq : Reopenable q q') (h : PAEmptyValid (impCode p q) d) :
    PAEmptyValid (impCode (allCode p) (allCode q)) (proofApp (allCode (impCode p q)) (forallDistProof p p' q') (forkV 6 d)) := by
  have hGen : PAEmptyValid (allCode (impCode p q)) (forkV 6 d) := ⟨paAll h.1,genSort h.2.1,genEmptyChecks h.1.1 h.2.1 h.2.2⟩
  exact emptyApp (paAll h.1) (paImp (paAll hp.1) (paAll hq.1)) (forallDist hp hq) hGen
end PeanisBridge.TraceQuantifierLogic

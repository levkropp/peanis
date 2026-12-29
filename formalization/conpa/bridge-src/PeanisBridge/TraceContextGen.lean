import PeanisBridge.TraceStepProofTransport
namespace PeanisBridge.TraceContextGen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceModelRelation PeanisBridge.TraceActualAtoms PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TraceIndProof PeanisBridge.TracePAFormula PeanisBridge.TraceStepEquality PeanisBridge.TraceStepTemplate PeanisBridge.TraceStepProofTransport PeanisBridge.TraceFormulaScope PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def MapContext (s g g' : V) : Prop := HasAtom 17 (forkV (forkV s g) g')

theorem ctxMapNil {s : V} (hs : HasAtom 7 s) : MapContext s 0 0 := by
  have h := actualUnary 97 (r_isS (.slot 0)) (r_mapCtx (.slot 0) p_nil p_nil) s
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs) (by rfl)
  simpa [MapContext,r_mapCtx,p_nil,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem ctxMapCons {s g g' p p' : V} (hs : HasAtom 7 s) (hg : HasAtom 6 g) (hg' : HasAtom 6 g')
    (hp : FSub s p p') (hm : MapContext s g g') : MapContext s (ctxCons p g) (ctxCons p' g') := by
  have h := actualSevenFive 98 (r_isS (.slot 4)) (r_isF (.slot 3)) (r_isG (.slot 2)) (r_isF (.slot 1)) (r_isG (.slot 0))
    (r_subF (.slot 4) (.slot 3) (.slot 1)) (r_mapCtx (.slot 4) (.slot 2) (.slot 0))
    (r_mapCtx (.slot 4) (p_cons (.slot 3) (.slot 2)) (p_cons (.slot 1) (.slot 0))) s p g p' g'
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.1)
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.2.1)
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg')
    (by simpa [SubF,r_subF,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hp.2.2)
    (by simpa [MapContext,r_mapCtx,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hm) (by rfl)
  simpa [MapContext,ctxCons,r_mapCtx,p_cons,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paGenContext {g g' p d : V} (hg : HasAtom 6 g) (hg' : HasAtom 6 g') (hp : HasAtom 3 p) (hd : HasAtom 5 d)
    (hm : MapContext 0 g g') (hc : PAContextChecks g' p d) : PAContextChecks g (allCode p) (forkV 6 d) := by
  have h := actualSevenFive 113 (r_isM (.slot 4)) (r_isG (.slot 3)) (r_isF (.slot 2)) (r_isD (.slot 1)) (r_isG (.slot 0))
    (r_mapCtx p_upN (.slot 3) (.slot 0)) (r_checks (.slot 4) (.slot 0) (.slot 2) (.slot 1))
    (r_checks (.slot 4) (.slot 3) (p_allN (.slot 2)) (p_genN (.slot 1))) (0:V) g p d g'
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg')
    (by simpa [MapContext,r_mapCtx,p_upN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hm)
    (by simpa [PAContextChecks,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hc) (by rfl)
  simpa [PAContextChecks,allCode,r_checks,p_allN,p_genN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem stepTransportContext {g p y d F : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hb : FormulaFreeBound F (template p))
    (hg : HasAtom 6 g) (hd : HasAtom 5 d) (hplus : PAContextChecks g (plusBody p) d)
    (hsubst : FSub (forkV 2 (succTerm (vCode 0))) (sigmaFormulaCode 2 (template p)) y) :
    PAContextChecks g y (proofSubst (sigmaFormulaCode 2 (template p)) (addTerm (vCode 0) oneCode) (succTerm (vCode 0)) stepBodyProof d) := by
  have ht : HasAtom (2:V) (addTerm (vCode 0) oneCode) := hasAdd (hasVar 0) (hasSucc hasZero)
  have hu : HasAtom (2:V) (succTerm (vCode 0)) := hasSucc (hasVar 0)
  have htemplate : PAForm (sigmaFormulaCode 2 (template p)) := paFormulaTrace 2 _ (templateSort hp).isUFormula
  exact paSubst hg htemplate ht hu (stepBodyValid (V:=V)).2.1 hd (plusTemplateTrace hp hb) hsubst (stepBodyContext hg) hplus
end PeanisBridge.TraceContextGen

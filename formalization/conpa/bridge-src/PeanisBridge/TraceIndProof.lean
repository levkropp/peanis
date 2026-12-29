import PeanisBridge.TraceSpecProof
namespace PeanisBridge.TraceIndProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceHasAtom PeanisBridge.TraceActualAtoms PeanisBridge.TraceProofAtoms PeanisBridge.TraceLogicalProof PeanisBridge.TraceGenEmpty PeanisBridge.TracePAFormula PeanisBridge.TraceTermSyntax PeanisBridge.TraceFormulaSubRules PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def inductionCode (p b s : V) : V := impCode b (impCode (allCode (impCode p s)) (allCode p))

theorem indSort {p : V} (hp : HasAtom 3 p) : HasAtom 5 (forkV 11 p) := by
  have h := actualUnary 33 (r_isF (.slot 0)) (r_isD (p_ind (.slot 0))) p
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp) (by rfl)
  simpa [r_isD,p_ind,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem stepBinderTrace {p s : V} (hp : HasAtom 3 p) (hs : HasAtom 3 s) : HasAtom 23 (forkV (forkV p s) (allCode (impCode p s))) := by
  have h := actualBinary 122 (r_isF (.slot 1)) (r_isF (.slot 0))
    (r_mkAllImp (.slot 1) (.slot 0) (p_allN (p_imp (.slot 1) (.slot 0)))) p s
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs) (by rfl)
  simpa [allCode,impCode,r_mkAllImp,p_allN,p_imp,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem shapeIndTrace {p b s : V} (hp : PAForm p) (hb : PAForm b) (hs : PAForm s)
    (hz : FSub (forkV 2 (forkV 1 0)) p b) (hstep : FSub (forkV 4 0) p s) : HasAtom 24 (forkV p (inductionCode p b s)) := by
  have hbnd := stepBinderTrace hp.1 hs.1
  have hall := paAll (paImp hp hs)
  have h := actualSevenFour 121 (r_isF (.slot 3)) (r_isF (.slot 2)) (r_isF (.slot 1)) (r_isF (.slot 0))
    (r_subF (p_atN p_zero) (.slot 3) (.slot 2)) (r_subF p_step (.slot 3) (.slot 0)) (r_mkAllImp (.slot 3) (.slot 0) (.slot 1))
    (r_indAx (.slot 3) (p_imp (.slot 2) (p_imp (.slot 1) (p_allN (.slot 3))))) p b (allCode (impCode p s)) s
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hall.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs.1)
    (by simpa [SubF,r_subF,p_atN,p_zero,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hz.2.2)
    (by simpa [SubF,r_subF,p_step,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hstep.2.2)
    (by simpa [r_mkAllImp,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hbnd) (by rfl)
  simpa [inductionCode,impCode,allCode,r_indAx,p_imp,p_allN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paInd {g p q : V} (hg : HasAtom 6 g) (hp : PAForm p) (hq : HasAtom 3 q) (hax : HasAtom 24 (forkV p q)) :
    PAContextChecks g q (forkV 11 p) := by
  have h := actualSevenFour 124 (r_isM (.slot 3)) (r_isG (.slot 2)) (r_isF (.slot 1)) (r_isF (.slot 0))
    (r_perm (.slot 3) (.slot 0)) (r_arith (.slot 0)) (r_indAx (.slot 0) (.slot 1))
    (r_checks (.slot 3) (.slot 2) (.slot 1) (p_ind (.slot 0))) (0:V) g q p
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hq)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.1)
    (by simpa [r_perm,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hp.2.2)
    (by simpa [r_arith,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp.2.1)
    (by simpa [r_indAx,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hax) (by rfl)
  simpa [PAContextChecks,r_checks,p_ind,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem indAxiom {p b s : V} (hp : PAForm p) (hb : PAForm b) (hs : PAForm s)
    (hz : FSub (forkV 2 (forkV 1 0)) p b) (hstep : FSub (forkV 4 0) p s) : PAEmptyValid (inductionCode p b s) (forkV 11 p) := by
  have hf : PAForm (inductionCode p b s) := paImp hb (paImp (paAll (paImp hp hs)) (paAll hp))
  refine ⟨hf,indSort hp.1,?_⟩
  simpa [PAEmptyChecks,PAContextChecks,forkV] using (paInd (V:=V) emptyCtx hp hf.1 (shapeIndTrace hp hb hs hz hstep))

theorem lawSort {l : V} (hl : HasAtom 4 l) : HasAtom 5 (forkV 2 l) := by
  have h := actualUnary 24 (r_isL (.slot 0)) (r_isD (p_law (.slot 0))) l
    (by simpa [r_isL,Peanis.Self.Atom.key,codeModel,Peanis.push] using hl) (by rfl)
  simpa [r_isD,p_law,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem paLaw {g p l : V} (hg : HasAtom 6 g) (hp : HasAtom 3 p) (hl : HasAtom 4 l) (hc : HasAtom 19 (forkV l p)) :
    PAContextChecks g p (forkV 2 l) := by
  have h := actualFiveFour 109 (r_isM (.slot 3)) (r_isG (.slot 2)) (r_isF (.slot 1)) (r_isL (.slot 0)) (r_claim (.slot 0) (.slot 1))
    (r_checks (.slot 3) (.slot 2) (.slot 1) (p_law (.slot 0))) (0:V) g p l
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using hg)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isL,Peanis.Self.Atom.key,codeModel,Peanis.push] using hl)
    (by simpa [r_claim,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hc) (by rfl)
  simpa [PAContextChecks,r_checks,p_law,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem reflLawSort {t : V} (ht : HasAtom 2 t) : HasAtom 4 (forkV 0 t) := by
  have h := actualUnary 15 (r_isT (.slot 0)) (r_isL (p_refl (.slot 0))) t
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht) (by rfl)
  simpa [r_isL,p_refl,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem reflLawClaim {t : V} (ht : HasAtom 2 t) : HasAtom 19 (forkV (forkV 0 t) (eqCode t t)) := by
  have h := actualUnary 101 (r_isT (.slot 0)) (r_claim (p_refl (.slot 0)) (p_eq (.slot 0) (.slot 0))) t
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht) (by rfl)
  simpa [r_claim,p_refl,p_eq,eqCode,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem addZeroLawSort {t : V} (ht : HasAtom 2 t) : HasAtom 4 (forkV 3 t) := by
  have h := actualUnary 18 (r_isT (.slot 0)) (r_isL (p_add0 (.slot 0))) t
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht) (by rfl)
  simpa [r_isL,p_add0,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem addZeroLawClaim {t : V} (ht : HasAtom 2 t) : HasAtom 19 (forkV (forkV 3 t) (eqCode (forkV 3 (forkV t (forkV 1 0))) t)) := by
  have h := actualUnary 104 (r_isT (.slot 0)) (r_claim (p_add0 (.slot 0)) (p_eq (p_add (.slot 0) p_zero) (.slot 0))) t
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht) (by rfl)
  simpa [r_claim,p_add0,p_add,p_zero,p_eq,eqCode,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem addSuccLawSort {s t : V} (hs : HasAtom 2 s) (ht : HasAtom 2 t) : HasAtom 4 (forkV 4 (forkV s t)) := by
  have h := actualBinary 19 (r_isT (.slot 1)) (r_isT (.slot 0)) (r_isL (p_addS (.slot 1) (.slot 0))) s t
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht) (by rfl)
  simpa [r_isL,p_addS,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem addSuccLawClaim {s t : V} (hs : HasAtom 2 s) (ht : HasAtom 2 t) : HasAtom 19 (forkV (forkV 4 (forkV s t)) (eqCode (forkV 3 (forkV s (forkV 2 t))) (forkV 2 (forkV 3 (forkV s t))))) := by
  have h := actualBinary 105 (r_isT (.slot 1)) (r_isT (.slot 0))
    (r_claim (p_addS (.slot 1) (.slot 0)) (p_eq (p_add (.slot 1) (p_succ (.slot 0))) (p_succ (p_add (.slot 1) (.slot 0))))) s t
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ht) (by rfl)
  simpa [r_claim,p_addS,p_add,p_succ,p_eq,eqCode,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

end PeanisBridge.TraceIndProof

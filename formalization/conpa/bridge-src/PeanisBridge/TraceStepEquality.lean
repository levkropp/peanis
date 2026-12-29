import PeanisBridge.TraceIndProof
namespace PeanisBridge.TraceStepEquality
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceTermSyntax PeanisBridge.TraceTermSubRules PeanisBridge.TraceFormulaSubRules PeanisBridge.TraceNumSub PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TraceIndProof PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def zCode : V := forkV 1 0
def oneCode : V := forkV 2 zCode
def vCode (i : V) : V := forkV 0 i
def addTerm (a b : V) : V := forkV 3 (forkV a b)
def succTerm (a : V) : V := forkV 2 a
def stepEq (t : V) : V := eqCode (addTerm t oneCode) (succTerm t)
def replacementTemplate : V := eqCode (addTerm (vCode 1) oneCode) (succTerm (vCode 0))
def stepBodyProof : V := proofSubst replacementTemplate (addTerm (vCode 0) zCode) (vCode 0)
    (forkV 2 (forkV 3 (vCode 0))) (forkV 2 (forkV 4 (forkV (vCode 0) zCode)))

theorem stepFormula {t : V} (ht : HasAtom 2 t) : PAForm (stepEq t) :=
  paEq (hasAdd ht (hasSucc hasZero)) (hasSucc ht)

theorem replacementTrace {t : V} (ht : HasAtom 2 t) : FSub (forkV 2 t) (replacementTemplate : V)
    (eqCode (addTerm (vCode 0) oneCode) (succTerm t)) := by
  have hs := atSort ht
  have h0 : HasAtom (2:V) (vCode 0) := hasVar 0
  have h1 : HasAtom (2:V) (vCode 1) := hasVar 1
  have hz : HasAtom (2:V) zCode := hasZero
  have ho : HasAtom (2:V) oneCode := hasSucc hz
  have hsub0 := subVarTrace hs ht (numAtZero ht)
  have hsub1 : SubT (forkV 2 t) (vCode 1) (vCode 0) := by
    simpa [vCode] using (subVarTrace hs h0 (numAtSucc ht 0))
  have hsubOne : SubT (forkV 2 t) oneCode oneCode := subSuccTrace hs hz hz (subZeroTrace hs)
  exact subEqTrace hs (hasAdd h1 ho) (hasSucc h0) (hasAdd h0 ho) (hasSucc ht)
    (subAddTrace hs h1 ho h0 ho hsub1 hsubOne) (subSuccTrace hs h0 ht hsub0)

theorem stepBodyValid : PAEmptyValid (stepEq (vCode 0) : V) (stepBodyProof : V) := by
  have hv : HasAtom (2:V) (vCode 0) := hasVar 0
  have hz : HasAtom (2:V) zCode := hasZero
  have ho : HasAtom (2:V) oneCode := hasSucc hz
  have hs := hasAdd hv hz
  have hd := lawSort (addZeroLawSort hv)
  have he := lawSort (addSuccLawSort hv hz)
  have htemplate : PAForm (replacementTemplate : V) := paEq (hasAdd (hasVar 1) ho) (hasSucc hv)
  have heq := paEq hs hv
  have hde := paLaw emptyCtx heq.1 (addZeroLawSort hv) (addZeroLawClaim hv)
  have hbefore := paEq (hasAdd hv ho) (hasSucc hs)
  have hre := paLaw emptyCtx hbefore.1 (addSuccLawSort hv hz) (addSuccLawClaim hv hz)
  have hcheck := paSubst emptyCtx htemplate hs hv hd he (replacementTrace hs) (replacementTrace hv) hde hre
  refine ⟨stepFormula hv,substSort htemplate.1 hs hv hd he,?_⟩
  simpa [stepBodyProof,stepEq,addTerm,PAEmptyChecks,PAContextChecks,forkV] using hcheck

theorem stepUniversalValid : PAEmptyValid (allCode (stepEq (vCode 0)) : V) (forkV 6 (stepBodyProof : V)) := by
  have h := stepBodyValid (V:=V)
  exact ⟨paAll h.1,genSort h.2.1,genEmptyChecks h.1.1 h.2.1 h.2.2⟩

theorem stepSpecialization {t : V} (ht : HasAtom 2 t) : FSub (forkV 2 t) (stepEq (vCode 0)) (stepEq t) := by
  have hs := atSort ht
  have hv : HasAtom (2:V) (vCode 0) := hasVar 0
  have hz : HasAtom (2:V) zCode := hasZero
  have ho : HasAtom (2:V) oneCode := hasSucc hz
  have hsub := subVarTrace hs ht (numAtZero ht)
  have hsubOne : SubT (forkV 2 t) oneCode oneCode := subSuccTrace hs hz hz (subZeroTrace hs)
  exact subEqTrace hs (hasAdd hv ho) (hasSucc hv) (hasAdd ht ho) (hasSucc ht)
    (subAddTrace hs hv ho ht ho hsub hsubOne) (subSuccTrace hs hv ht hsub)

theorem addOneSuccValid {t : V} (ht : HasAtom 2 t) : PAEmptyValid (stepEq t) (proofSpec (stepEq (vCode 0)) t (forkV 6 stepBodyProof)) := by
  have hv := stepUniversalValid (V:=V)
  have hb := stepBodyValid (V:=V)
  have hc : PAContextChecks (0:V) (allCode (stepEq (vCode 0))) (forkV 6 stepBodyProof) := by
    simpa [PAEmptyChecks,PAContextChecks,forkV] using hv.2.2
  have hs := paSpec emptyCtx hb.1 ht hv.2.1 (stepSpecialization ht) hc
  refine ⟨stepFormula ht,specSort hb.1.1 ht hv.2.1,?_⟩
  simpa [PAEmptyChecks,PAContextChecks,forkV] using hs
end PeanisBridge.TraceStepEquality

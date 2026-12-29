import PeanisBridge.TraceTermSyntax
import PeanisBridge.InverseFormulaCode

namespace PeanisBridge.TraceFormulaSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex eqIndex_ne_ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceTermSyntax PeanisBridge.TraceModelRelation
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem hasBot : HasAtom (3:V) 0 := by
  have h := hasNullary (V:=V) 9 3 p_bot (by rfl)
  simpa [p_bot,codeModel] using h

theorem hasEq {a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) : HasAtom 3 (eqCode a b) := by
  have h := hasBinary 10 2 2 3 (p_eq (.slot 1) (.slot 0)) a b ha hb (by rfl)
  simpa [p_eq,codeModel,Peanis.push,eqCode,forkV] using h

theorem hasImp {a b : V} (ha : HasAtom 3 a) (hb : HasAtom 3 b) : HasAtom 3 (impCode a b) := by
  have h := hasBinary 12 3 3 3 (p_imp (.slot 1) (.slot 0)) a b ha hb (by rfl)
  simpa [p_imp,codeModel,Peanis.push,impCode,forkV] using h

theorem hasAll {a : V} (ha : HasAtom 3 a) : HasAtom 3 (allCode a) := by
  have h := hasUnary 13 3 3 (p_allN (.slot 0)) a ha (by rfl)
  simpa [p_allN,codeModel,Peanis.push,allCode,forkV] using h

theorem hasNeg {a : V} (ha : HasAtom 3 a) : HasAtom 3 (negCode a) := hasImp ha hasBot

theorem hasAnd {a b : V} (ha : HasAtom 3 a) (hb : HasAtom 3 b) : HasAtom 3 (andCode a b) :=
  hasNeg (hasImp ha (hasNeg hb))

theorem hasOr {a b : V} (ha : HasAtom 3 a) (hb : HasAtom 3 b) : HasAtom 3 (orCode a b) :=
  hasImp (hasNeg ha) hb

theorem hasEx {a : V} (ha : HasAtom 3 a) : HasAtom 3 (exCode a) :=
  hasNeg (hasAll (hasNeg ha))

theorem hasLess {a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) : HasAtom 3 (lessCode a b) :=
  by
  have hv : HasAtom (2:V) 0 := by simpa [forkV] using hasVar (0:V)
  exact hasEx (hasEq (hasAdd (hasSucc ha) hv) hb)

theorem hasRelCode (n k R v : V) (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) : HasAtom 3 (relCode n R v) := by
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change HasAtom 3 (relCode n (eqIndex:V) v)
    simp [relCode]
    exact hasEq (hasTermTrace n _ (hv.nth (by norm_num : (0:V)<2)))
      (hasTermTrace n _ (hv.nth (by norm_num : (1:V)<2)))
  · change HasAtom 3 (relCode n (ltIndex:V) v)
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn]
    exact hasLess (hasTermTrace (n+1) _ (hv.nth (by norm_num : (0:V)<2)).termBShift)
      (hasTermTrace (n+1) _ (hv.nth (by norm_num : (1:V)<2)).termBShift)

/-- Every internal Foundation formula, at arbitrary model binder depth,
    has a Peanis formula-sort Horn trace. The construction's parameter-aware
    Sigma-one induction is essential for the quantifier branches. -/
theorem hasFormulaTrace (n p : V) (hp : IsUFormula ℒₒᵣ p) : HasAtom 3 (sigmaFormulaCode n p) := by
  suffices ∀ n p : V, IsUFormula ℒₒᵣ p → HasAtom 3 (InverseFormulaCode.construction.result ℒₒᵣ n p) by
    exact this n p hp
  apply (InverseFormulaCode.construction (V:=V)).uformula_result_induction (P:=fun (_ _ y : V)=>HasAtom 3 y)
  · definability
  · intro n k R v hR hv; exact hasRelCode n k R v hR hv
  · intro n k R v hR hv; exact hasNeg (hasRelCode n k R v hR hv)
  · intro n; exact hasImp hasBot hasBot
  · intro n; exact hasBot
  · intro n p q hp hq ihp ihq; exact hasAnd ihp ihq
  · intro n p q hp hq ihp ihq; exact hasOr ihp ihq
  · intro n p hp ih
    rw [← sigmaFormulaCode, sigmaFormulaCode_all n hp]
    exact hasAll (by simpa [InverseFormulaCode.construction,sigmaFormulaCode] using! ih)
  · intro n p hp ih
    rw [← sigmaFormulaCode, sigmaFormulaCode_ex n hp]
    exact hasEx (by simpa [InverseFormulaCode.construction,sigmaFormulaCode] using! ih)
end PeanisBridge.TraceFormulaSyntax

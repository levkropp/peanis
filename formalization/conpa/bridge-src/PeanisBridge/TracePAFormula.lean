import PeanisBridge.TraceMultiPremise

namespace PeanisBridge.TracePAFormula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isRel_iff_LOR eqIndex ltIndex)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceTermSyntax PeanisBridge.TraceFormulaSyntax PeanisBridge.TraceModelRelation PeanisBridge.TraceMultiPremise
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def PAForm (a : V) : Prop := HasAtom 3 a ∧ HasAtom 11 a ∧ HasAtom 12 (forkV 0 a)
instance paFormDefinable : 𝚺ᴬ₁-Predicate (PAForm : V→Prop) := by
  unfold PAForm forkV; definability

theorem paBot : PAForm (0:V) := by
  refine ⟨hasBot,?_,?_⟩
  · have h := hasNullary (V:=V) 57 11 p_bot (by rfl)
    simpa [p_bot,codeModel] using h
  · have h := hasNullary (V:=V) 63 12 (.pair p_pa p_bot) (by rfl)
    simpa [p_pa,p_bot,codeModel,forkV] using h

theorem paEq {a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) : PAForm (eqCode a b) := by
  refine ⟨hasEq ha hb,?_,?_⟩
  · have h := hasBinary 58 2 2 11 (p_eq (.slot 1) (.slot 0)) a b ha hb (by rfl)
    simpa [p_eq,codeModel,Peanis.push,eqCode,forkV] using h
  · have h := hasBinary 64 2 2 12 (.pair p_pa (p_eq (.slot 1) (.slot 0))) a b ha hb (by rfl)
    simpa [p_pa,p_eq,codeModel,Peanis.push,eqCode,forkV] using h

theorem paImp {a b : V} (ha : PAForm a) (hb : PAForm b) : PAForm (impCode a b) := by
  refine ⟨hasImp ha.1 hb.1,?_,?_⟩
  · have h := hasFour 60 3 3 11 11 11 (.slot 1) (.slot 0) (.slot 1) (.slot 0)
      (p_imp (.slot 1) (.slot 0)) a b (by simpa [codeModel,Peanis.push] using ha.1)
      (by simpa [codeModel,Peanis.push] using hb.1) (by simpa [codeModel,Peanis.push] using ha.2.1)
      (by simpa [codeModel,Peanis.push] using hb.2.1) (by rfl)
    simpa [p_imp,codeModel,Peanis.push,impCode,forkV] using h
  · have h := hasFour 65 3 3 12 12 12 (.slot 1) (.slot 0) (.pair p_pa (.slot 1)) (.pair p_pa (.slot 0))
      (.pair p_pa (p_imp (.slot 1) (.slot 0))) a b (by simpa [codeModel,Peanis.push] using ha.1)
      (by simpa [codeModel,Peanis.push] using hb.1)
      (by simpa [p_pa,codeModel,Peanis.push,forkV] using ha.2.2)
      (by simpa [p_pa,codeModel,Peanis.push,forkV] using hb.2.2) (by rfl)
    simpa [p_pa,p_imp,codeModel,Peanis.push,impCode,forkV] using h

theorem paAll {a : V} (ha : PAForm a) : PAForm (allCode a) := by
  refine ⟨hasAll ha.1,?_,?_⟩
  · have h := hasTwoOneBinder 61 3 11 11 (.slot 0) (.slot 0) (p_allN (.slot 0)) a
      (by simpa [codeModel,Peanis.push] using ha.1) (by simpa [codeModel,Peanis.push] using ha.2.1) (by rfl)
    simpa [p_allN,codeModel,Peanis.push,allCode,forkV] using h
  · have h := hasTwoOneBinder 66 3 12 12 (.slot 0) (.pair p_pa (.slot 0)) (.pair p_pa (p_allN (.slot 0))) a
      (by simpa [codeModel,Peanis.push] using ha.1) (by simpa [p_pa,codeModel,Peanis.push,forkV] using ha.2.2) (by rfl)
    simpa [p_pa,p_allN,codeModel,Peanis.push,allCode,forkV] using h

theorem paNeg {a : V} (ha : PAForm a) : PAForm (negCode a) := paImp ha paBot
theorem paAnd {a b : V} (ha : PAForm a) (hb : PAForm b) : PAForm (andCode a b) := paNeg (paImp ha (paNeg hb))
theorem paOr {a b : V} (ha : PAForm a) (hb : PAForm b) : PAForm (orCode a b) := paImp (paNeg ha) hb
theorem paEx {a : V} (ha : PAForm a) : PAForm (exCode a) := paNeg (paAll (paNeg ha))
theorem paLess {a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) : PAForm (lessCode a b) := by
  have hv : HasAtom (2:V) 0 := by simpa [forkV] using hasVar (0:V)
  exact paEx (paEq (hasAdd (hasSucc ha) hv) hb)

theorem paRelCode (n k R v : V) (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) : PAForm (relCode n R v) := by
  rcases isRel_iff_LOR.mp hR with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · change PAForm (relCode n (eqIndex:V) v)
    simp [relCode]
    exact paEq (hasTermTrace n _ (hv.nth (by norm_num : (0:V)<2)))
      (hasTermTrace n _ (hv.nth (by norm_num : (1:V)<2)))
  · change PAForm (relCode n (ltIndex:V) v)
    have hn : (ltIndex:V) ≠ (eqIndex:V) := by simp [ltIndex,eqIndex]
    simp [relCode,hn]
    exact paLess (hasTermTrace (n+1) _ (hv.nth (by norm_num : (0:V)<2)).termBShift)
      (hasTermTrace (n+1) _ (hv.nth (by norm_num : (1:V)<2)).termBShift)

/-- Every internal arithmetic formula has actual numerical traces for the
    Peanis formula, arithmetic and PA-mode permission predicates. -/
theorem paFormulaTrace (n p : V) (hp : IsUFormula ℒₒᵣ p) : PAForm (sigmaFormulaCode n p) := by
  suffices ∀ n p : V, IsUFormula ℒₒᵣ p → PAForm (InverseFormulaCode.construction.result ℒₒᵣ n p) by
    exact this n p hp
  apply (InverseFormulaCode.construction (V:=V)).uformula_result_induction (P:=fun (_ _ y : V)=>PAForm y)
  · definability
  · intro n k R v hR hv; exact paRelCode n k R v hR hv
  · intro n k R v hR hv; exact paNeg (paRelCode n k R v hR hv)
  · intro n; exact paImp paBot paBot
  · intro n; exact paBot
  · intro n p q hp hq ihp ihq; exact paAnd ihp ihq
  · intro n p q hp hq ihp ihq; exact paOr ihp ihq
  · intro n p hp ih
    rw [← sigmaFormulaCode, sigmaFormulaCode_all n hp]
    exact paAll (by simpa [InverseFormulaCode.construction,sigmaFormulaCode] using! ih)
  · intro n p hp ih
    rw [← sigmaFormulaCode, sigmaFormulaCode_ex n hp]
    exact paEx (by simpa [InverseFormulaCode.construction,sigmaFormulaCode] using! ih)
end PeanisBridge.TracePAFormula

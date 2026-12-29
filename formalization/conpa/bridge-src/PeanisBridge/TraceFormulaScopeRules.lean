import PeanisBridge.TraceTermScope
import PeanisBridge.TracePAFormula

namespace PeanisBridge.TraceFormulaScopeRules
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceTermSyntax PeanisBridge.TraceFormulaSyntax PeanisBridge.TraceTermScope PeanisBridge.TraceModelRelation PeanisBridge.TraceManyPremise
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def ScopeF (d e f : V) : Prop := HasAtom 10 (forkV (forkV d e) f)
instance scopeFDefinable : 𝚺ᴬ₁-Relation₃ (ScopeF : V→V→V→Prop) := by unfold ScopeF forkV; definability

def Scoped (d e f : V) : Prop := HasAtom 3 f ∧ ScopeF d e f
instance scopedDefinable : 𝚺ᴬ₁-Relation₃ (Scoped : V→V→V→Prop) := by unfold Scoped ScopeF forkV; definability

theorem scopedBot (d e : V) : Scoped d e 0 := by
  refine ⟨hasBot,?_⟩
  have h := hasBinary 51 0 0 10 (.pair (.pair (.slot 1) (.slot 0)) p_bot) d e (hasNumTrace d) (hasNumTrace e) (by rfl)
  simpa [ScopeF,p_bot,codeModel,Peanis.push,forkV] using h

theorem scopedEq {d e a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) (hsa : ScopeT d a) (hsb : ScopeT d b) : Scoped d e (eqCode a b) := by
  refine ⟨hasEq ha hb,?_⟩
  have h := hasSixFour 52 0 0 2 2 9 9 10 (.slot 3) (.slot 2) (.slot 1) (.slot 0)
    (.pair (.slot 3) (.slot 1)) (.pair (.slot 3) (.slot 0))
    (.pair (.pair (.slot 3) (.slot 2)) (p_eq (.slot 1) (.slot 0))) d e a b
    (by simpa [codeModel,Peanis.push] using hasNumTrace d)
    (by simpa [codeModel,Peanis.push] using hasNumTrace e)
    (by simpa [codeModel,Peanis.push] using ha) (by simpa [codeModel,Peanis.push] using hb)
    (by simpa [ScopeT,codeModel,Peanis.push,forkV] using hsa)
    (by simpa [ScopeT,codeModel,Peanis.push,forkV] using hsb) (by rfl)
  simpa [ScopeF,p_eq,eqCode,codeModel,Peanis.push,forkV] using h

theorem scopedImp {d e a b : V} (ha : Scoped d e a) (hb : Scoped d e b) : Scoped d e (impCode a b) := by
  refine ⟨hasImp ha.1 hb.1,?_⟩
  have h := hasSixFour 54 0 0 3 3 10 10 10 (.slot 3) (.slot 2) (.slot 1) (.slot 0)
    (.pair (.pair (.slot 3) (.slot 2)) (.slot 1)) (.pair (.pair (.slot 3) (.slot 2)) (.slot 0))
    (.pair (.pair (.slot 3) (.slot 2)) (p_imp (.slot 1) (.slot 0))) d e a b
    (by simpa [codeModel,Peanis.push] using hasNumTrace d)
    (by simpa [codeModel,Peanis.push] using hasNumTrace e)
    (by simpa [codeModel,Peanis.push] using ha.1) (by simpa [codeModel,Peanis.push] using hb.1)
    (by simpa [ScopeF,codeModel,Peanis.push,forkV] using ha.2)
    (by simpa [ScopeF,codeModel,Peanis.push,forkV] using hb.2) (by rfl)
  simpa [ScopeF,p_imp,impCode,codeModel,Peanis.push,forkV] using h

theorem scopedAll {d e a : V} (ha : Scoped (d+1) e a) : Scoped d e (allCode a) := by
  refine ⟨hasAll ha.1,?_⟩
  have h := hasFourThree 55 0 0 3 10 10 (.slot 2) (.slot 1) (.slot 0)
    (.pair (.pair (p_s (.slot 2)) (.slot 1)) (.slot 0))
    (.pair (.pair (.slot 2) (.slot 1)) (p_allN (.slot 0))) d e a
    (by simpa [codeModel,Peanis.push] using hasNumTrace d)
    (by simpa [codeModel,Peanis.push] using hasNumTrace e)
    (by simpa [codeModel,Peanis.push] using ha.1)
    (by simpa [ScopeF,p_s,codeModel,Peanis.push,forkV] using ha.2) (by rfl)
  simpa [ScopeF,p_allN,allCode,codeModel,Peanis.push,forkV] using h

theorem scopedNeg {d e a : V} (ha : Scoped d e a) : Scoped d e (negCode a) := scopedImp ha (scopedBot _ _)
theorem scopedAnd {d e a b : V} (ha : Scoped d e a) (hb : Scoped d e b) : Scoped d e (andCode a b) := scopedNeg (scopedImp ha (scopedNeg hb))
theorem scopedOr {d e a b : V} (ha : Scoped d e a) (hb : Scoped d e b) : Scoped d e (orCode a b) := scopedImp (scopedNeg ha) hb
theorem scopedEx {d e a : V} (ha : Scoped (d+1) e a) : Scoped d e (exCode a) := scopedNeg (scopedAll (scopedNeg ha))
theorem scopedLess {d e a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) (hsa : ScopeT (d+1) a) (hsb : ScopeT (d+1) b) : Scoped d e (lessCode a b) := by
  have hv : HasAtom (2:V) 0 := by simpa [forkV] using hasVar (0:V)
  have hsv : ScopeT (d+1) 0 := by simpa [forkV] using scopeVar (d+1) 0 (by simp)
  exact scopedEx (scopedEq (hasAdd (hasSucc ha) hv) hb (scopeAdd (hasSucc ha) hv (scopeSucc ha hsa) hsv) hsb)

theorem termBShiftFree (t : V) (ht : IsUTerm ℒₒᵣ t) : termFreeVariables ℒₒᵣ (termBShift ℒₒᵣ t) = termFreeVariables ℒₒᵣ t := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func k f v hf hv ih =>
    rw [termBShift_func hf hv,termFreeVariables_func hf hv.isSemitermVec.termBShiftVec.isUTerm,termFreeVariables_func hf hv]
    congr 1
    apply nth_ext' k (len_termFreeVariablesVec hv.isSemitermVec.termBShiftVec.isUTerm) (len_termFreeVariablesVec hv)
    intro i hi
    rw [nth_termFreeVariablesVec hv.isSemitermVec.termBShiftVec.isUTerm hi,nth_termFreeVariablesVec hv hi,nth_termBShiftVec hv hi,ih i hi]

theorem freeBoundTermBShift {m t : V} (ht : IsUTerm ℒₒᵣ t) (h : FreeBound m t) : FreeBound m (termBShift ℒₒᵣ t) := by
  unfold FreeBound at *; rwa [termBShiftFree t ht]
end PeanisBridge.TraceFormulaScopeRules

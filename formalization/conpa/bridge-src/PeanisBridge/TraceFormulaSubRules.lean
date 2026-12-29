import PeanisBridge.TraceLiftIteration

namespace PeanisBridge.TraceFormulaSubRules
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceFormulaSyntax PeanisBridge.TraceModelRelation PeanisBridge.TraceActualAtoms PeanisBridge.TraceTermSubRules PeanisBridge.TraceNumSub
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def SubF (s a b : V) : Prop := HasAtom 16 (forkV (forkV s a) b)
def FSub (s a b : V) : Prop := HasAtom 3 a ∧ HasAtom 3 b ∧ SubF s a b
instance fSubDefinable : 𝚺ᴬ₁-Relation₃ (FSub : V→V→V→Prop) := by unfold FSub SubF forkV; definability

theorem subBotTrace {s : V} (hs : HasAtom 7 s) : FSub s 0 0 := by
  refine ⟨hasBot,hasBot,?_⟩
  have h := actualUnary 91 (r_isS (.slot 0)) (r_subF (.slot 0) p_bot p_bot) s
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs) (by rfl)
  simpa [SubF,r_subF,p_bot,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subEqTrace {s a b a' b' : V} (hs : HasAtom 7 s) (ha : HasAtom 2 a) (hb : HasAtom 2 b)
    (ha' : HasAtom 2 a') (hb' : HasAtom 2 b') (hsa : SubT s a a') (hsb : SubT s b b') : FSub s (eqCode a b) (eqCode a' b') := by
  refine ⟨hasEq ha hb,hasEq ha' hb',?_⟩
  have h := actualSevenFive 92 (r_isS (.slot 4)) (r_isT (.slot 3)) (r_isT (.slot 2)) (r_isT (.slot 1)) (r_isT (.slot 0))
    (r_subT (.slot 4) (.slot 3) (.slot 1)) (r_subT (.slot 4) (.slot 2) (.slot 0))
    (r_subF (.slot 4) (p_eq (.slot 3) (.slot 2)) (p_eq (.slot 1) (.slot 0))) s a b a' b'
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha')
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb')
    (by simpa [SubT,r_subT,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hsa)
    (by simpa [SubT,r_subT,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hsb) (by rfl)
  simpa [SubF,r_subF,p_eq,eqCode,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subImpTrace {s a b a' b' : V} (hs : HasAtom 7 s) (ha : FSub s a a') (hb : FSub s b b') : FSub s (impCode a b) (impCode a' b') := by
  refine ⟨hasImp ha.1 hb.1,hasImp ha.2.1 hb.2.1,?_⟩
  have h := actualSevenFive 94 (r_isS (.slot 4)) (r_isF (.slot 3)) (r_isF (.slot 2)) (r_isF (.slot 1)) (r_isF (.slot 0))
    (r_subF (.slot 4) (.slot 3) (.slot 1)) (r_subF (.slot 4) (.slot 2) (.slot 0))
    (r_subF (.slot 4) (p_imp (.slot 3) (.slot 2)) (p_imp (.slot 1) (.slot 0))) s a b a' b'
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha.2.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb.2.1)
    (by simpa [SubF,r_subF,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using ha.2.2)
    (by simpa [SubF,r_subF,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hb.2.2) (by rfl)
  simpa [SubF,r_subF,p_imp,impCode,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subAllTrace {s a b : V} (hs : HasAtom 7 s) (ha : FSub (forkV 5 s) a b) : FSub s (allCode a) (allCode b) := by
  refine ⟨hasAll ha.1,hasAll ha.2.1,?_⟩
  have h := actualFourThree 95 (r_isS (.slot 2)) (r_isF (.slot 1)) (r_isF (.slot 0)) (r_subF (p_liftN (.slot 2)) (.slot 1) (.slot 0))
    (r_subF (.slot 2) (p_allN (.slot 1)) (p_allN (.slot 0))) s a b
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha.1)
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha.2.1)
    (by simpa [SubF,r_subF,p_liftN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using ha.2.2) (by rfl)
  simpa [SubF,r_subF,p_allN,allCode,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subNegTrace {s a b : V} (hs : HasAtom 7 s) (ha : FSub s a b) : FSub s (negCode a) (negCode b) := subImpTrace hs ha (subBotTrace hs)
theorem subAndTrace {s a b a' b' : V} (hs : HasAtom 7 s) (ha : FSub s a a') (hb : FSub s b b') : FSub s (andCode a b) (andCode a' b') := subNegTrace hs (subImpTrace hs ha (subNegTrace hs hb))
theorem subOrTrace {s a b a' b' : V} (hs : HasAtom 7 s) (ha : FSub s a a') (hb : FSub s b b') : FSub s (orCode a b) (orCode a' b') := subImpTrace hs (subNegTrace hs ha) hb
theorem subExTrace {s a b : V} (hs : HasAtom 7 s) (ha : FSub (forkV 5 s) a b) : FSub s (exCode a) (exCode b) := subNegTrace hs (subAllTrace hs (subNegTrace (liftSort hs) ha))

theorem subLessTrace {s a b a' b' : V} (hs : HasAtom 7 s) (ha : HasAtom 2 a) (hb : HasAtom 2 b) (ha' : HasAtom 2 a') (hb' : HasAtom 2 b')
    (hsa : SubT (forkV 5 s) a a') (hsb : SubT (forkV 5 s) b b') : FSub s (lessCode a b) (lessCode a' b') := by
  have hv : HasAtom (2:V) 0 := by simpa [forkV] using hasVar (0:V)
  have hvs : SubT (forkV 5 s) 0 0 := by simpa [forkV] using subVarTrace (liftSort hs) (hasVar (0:V)) (numLiftZero hs)
  have hsu := subSuccTrace (liftSort hs) ha ha' hsa
  have hsum := subAddTrace (liftSort hs) (hasSucc ha) hv (hasSucc ha') hv hsu hvs
  exact subExTrace hs (subEqTrace (liftSort hs) (hasAdd (hasSucc ha) hv) hb (hasAdd (hasSucc ha') hv) hb' hsum hsb)
end PeanisBridge.TraceFormulaSubRules

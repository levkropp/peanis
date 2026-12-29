import PeanisBridge.TraceActualAtoms

namespace PeanisBridge.TraceTermSubRules
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceModelRelation PeanisBridge.TraceActualAtoms
open PeanisBridge.InverseTermCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def Num (s i a : V) : Prop := HasAtom 13 (forkV (forkV s i) a)
def SubT (s a b : V) : Prop := HasAtom 15 (forkV (forkV s a) b)
instance subTDefinable : 𝚺ᴬ₁-Relation₃ (SubT : V→V→V→Prop) := by unfold SubT forkV; definability

theorem upSort : HasAtom (7:V) 0 := by
  have h := actualNullary (V:=V) 37 (r_isS p_upN) (by rfl)
  simpa [r_isS,p_upN,Peanis.Self.Atom.key,codeModel] using h

theorem numUp (i : V) : Num 0 i (forkV 0 (i+1)) := by
  have h := actualUnary 67 (r_isN (.slot 0)) (r_num p_upN (.slot 0) (p_v (p_s (.slot 0)))) i
    (by simpa [r_isN,Peanis.Self.Atom.key,codeModel,Peanis.push] using hasNumTrace i) (by rfl)
  simpa [Num,r_num,p_upN,p_v,p_s,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subVarTrace {s i a : V} (hs : HasAtom 7 s) (ha : HasAtom 2 a) (hn : Num s i a) : SubT s (forkV 0 i) a := by
  have h := actualFourThree 86 (r_isS (.slot 2)) (r_isN (.slot 1)) (r_isT (.slot 0)) (r_num (.slot 2) (.slot 1) (.slot 0))
    (r_subT (.slot 2) (p_v (.slot 1)) (.slot 0)) s i a
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isN,Peanis.Self.Atom.key,codeModel,Peanis.push] using hasNumTrace i)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha)
    (by simpa [Num,r_num,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hn) (by rfl)
  simpa [SubT,r_subT,p_v,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subZeroTrace {s : V} (hs : HasAtom 7 s) : SubT s (forkV 1 0) (forkV 1 0) := by
  have h := actualUnary 87 (r_isS (.slot 0)) (r_subT (.slot 0) p_zero p_zero) s
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs) (by rfl)
  simpa [SubT,r_subT,p_zero,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subSuccTrace {s a b : V} (hs : HasAtom 7 s) (ha : HasAtom 2 a) (hb : HasAtom 2 b) (hsub : SubT s a b) : SubT s (forkV 2 a) (forkV 2 b) := by
  have h := actualFourThree 88 (r_isS (.slot 2)) (r_isT (.slot 1)) (r_isT (.slot 0)) (r_subT (.slot 2) (.slot 1) (.slot 0))
    (r_subT (.slot 2) (p_succ (.slot 1)) (p_succ (.slot 0))) s a b
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb)
    (by simpa [SubT,r_subT,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hsub) (by rfl)
  simpa [SubT,r_subT,p_succ,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subAddTrace {s a b a' b' : V} (hs : HasAtom 7 s) (ha : HasAtom 2 a) (hb : HasAtom 2 b)
    (ha' : HasAtom 2 a') (hb' : HasAtom 2 b') (hsa : SubT s a a') (hsb : SubT s b b') : SubT s (forkV 3 (forkV a b)) (forkV 3 (forkV a' b')) := by
  have h := actualSevenFive 89 (r_isS (.slot 4)) (r_isT (.slot 3)) (r_isT (.slot 2)) (r_isT (.slot 1)) (r_isT (.slot 0))
    (r_subT (.slot 4) (.slot 3) (.slot 1)) (r_subT (.slot 4) (.slot 2) (.slot 0))
    (r_subT (.slot 4) (p_add (.slot 3) (.slot 2)) (p_add (.slot 1) (.slot 0))) s a b a' b'
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha')
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb')
    (by simpa [SubT,r_subT,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hsa)
    (by simpa [SubT,r_subT,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hsb) (by rfl)
  simpa [SubT,r_subT,p_add,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem subMulTrace {s a b a' b' : V} (hs : HasAtom 7 s) (ha : HasAtom 2 a) (hb : HasAtom 2 b)
    (ha' : HasAtom 2 a') (hb' : HasAtom 2 b') (hsa : SubT s a a') (hsb : SubT s b b') : SubT s (forkV 4 (forkV a b)) (forkV 4 (forkV a' b')) := by
  have h := actualSevenFive 90 (r_isS (.slot 4)) (r_isT (.slot 3)) (r_isT (.slot 2)) (r_isT (.slot 1)) (r_isT (.slot 0))
    (r_subT (.slot 4) (.slot 3) (.slot 1)) (r_subT (.slot 4) (.slot 2) (.slot 0))
    (r_subT (.slot 4) (p_mul (.slot 3) (.slot 2)) (p_mul (.slot 1) (.slot 0))) s a b a' b'
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha')
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb')
    (by simpa [SubT,r_subT,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hsa)
    (by simpa [SubT,r_subT,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hsb) (by rfl)
  simpa [SubT,r_subT,p_mul,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h
end PeanisBridge.TraceTermSubRules

import PeanisBridge.TraceTermUp

namespace PeanisBridge.TraceNumSub
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceTermSyntax PeanisBridge.TraceModelRelation PeanisBridge.TraceActualAtoms PeanisBridge.TraceTermSubRules
open PeanisBridge.InverseTermCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem atSort {a : V} (ha : HasAtom 2 a) : HasAtom 7 (forkV 2 a) := by
  have h := actualUnary 39 (r_isT (.slot 0)) (r_isS (p_atN (.slot 0))) a
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha) (by rfl)
  simpa [r_isS,p_atN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem stepSort : HasAtom (7:V) (forkV 4 0) := by
  have h := actualNullary (V:=V) 41 (r_isS p_step) (by rfl)
  simpa [r_isS,p_step,Peanis.Self.Atom.key,codeModel,forkV] using h

theorem liftSort {s : V} (hs : HasAtom 7 s) : HasAtom 7 (forkV 5 s) := by
  have h := actualUnary 42 (r_isS (.slot 0)) (r_isS (p_liftN (.slot 0))) s
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs) (by rfl)
  simpa [r_isS,p_liftN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem numAtZero {a : V} (ha : HasAtom 2 a) : Num (forkV 2 a) 0 a := by
  have h := actualUnary 69 (r_isT (.slot 0)) (r_num (p_atN (.slot 0)) p_zeroN (.slot 0)) a
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha) (by rfl)
  simpa [Num,r_num,p_atN,p_zeroN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem numAtSucc {a : V} (ha : HasAtom 2 a) (i : V) : Num (forkV 2 a) (i+1) (forkV 0 i) := by
  have h := actualBinary 70 (r_isT (.slot 1)) (r_isN (.slot 0)) (r_num (p_atN (.slot 1)) (p_s (.slot 0)) (p_v (.slot 0))) a i
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha)
    (by simpa [r_isN,Peanis.Self.Atom.key,codeModel,Peanis.push] using hasNumTrace i) (by rfl)
  simpa [Num,r_num,p_atN,p_s,p_v,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem numStepZero : Num (forkV 4 0 : V) 0 (forkV 2 (forkV 0 0)) := by
  have h := actualNullary (V:=V) 72 (r_num p_step p_zeroN (p_succ (p_v p_zeroN))) (by rfl)
  simpa [Num,r_num,p_step,p_zeroN,p_succ,p_v,Peanis.Self.Atom.key,codeModel,forkV] using h

theorem numStepSucc (i : V) : Num (forkV 4 0) (i+1) (forkV 0 (i+1)) := by
  have h := actualUnary 73 (r_isN (.slot 0)) (r_num p_step (p_s (.slot 0)) (p_v (p_s (.slot 0)))) i
    (by simpa [r_isN,Peanis.Self.Atom.key,codeModel,Peanis.push] using hasNumTrace i) (by rfl)
  simpa [Num,r_num,p_step,p_s,p_v,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem numLiftZero {s : V} (hs : HasAtom 7 s) : Num (forkV 5 s) 0 (forkV 0 0) := by
  have h := actualUnary 74 (r_isS (.slot 0)) (r_num (p_liftN (.slot 0)) p_zeroN (p_v p_zeroN)) s
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs) (by rfl)
  simpa [Num,r_num,p_liftN,p_zeroN,p_v,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem numLiftSucc {s i a b : V} (hs : HasAtom 7 s) (ha : HasAtom 2 a) (hb : HasAtom 2 b) (hn : Num s i a) (hup : SubT 0 a b) : Num (forkV 5 s) (i+1) b := by
  have h := actualSixFour 75 (r_isS (.slot 3)) (r_isN (.slot 2)) (r_isT (.slot 1)) (r_isT (.slot 0))
    (r_num (.slot 3) (.slot 2) (.slot 0)) (r_subT p_upN (.slot 0) (.slot 1))
    (r_num (p_liftN (.slot 3)) (p_s (.slot 2)) (.slot 1)) s i b a
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using hs)
    (by simpa [r_isN,Peanis.Self.Atom.key,codeModel,Peanis.push] using hasNumTrace i)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using hb)
    (by simpa [r_isT,Peanis.Self.Atom.key,codeModel,Peanis.push] using ha)
    (by simpa [Num,r_num,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hn)
    (by simpa [SubT,r_subT,p_upN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hup) (by rfl)
  simpa [Num,r_num,p_liftN,p_s,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h
end PeanisBridge.TraceNumSub

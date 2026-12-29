import Peanis.Self.Realize

/- Each clause preserves the interpretation by the actual functions in
   Kernel.lean. This direction excludes false positives and is independent
   of the executable search procedure. -/
namespace Peanis.Self

private theorem both {a b : Bool} (h : a) (k : b) : (a && b) = true :=
  h.symm ▸ k.symm ▸ (show (true && true) = true from rfl)

private theorem binary {A B C : Type} (f : A → B → C)
    {a x b y} (h : a = x) (k : b = y) : f a b = f x y :=
  congr (congrArg f h) k

theorem closed_reference : Closed reference where
  lessZero n := Nat.zero_lt_succ n
  lessSucc _ _ h := Nat.succ_lt_succ h
  scVar _ _ h := decide_eq_true h
  scZero _ := rfl
  scSucc _ _ h := h
  scAdd _ _ _ h k := both h k
  scMul _ _ _ h k := both h k
  scBot _ _ := rfl
  scEq _ _ _ _ h k := both h k
  scMem _ _ _ _ h k := both h (decide_eq_true k)
  scImp _ _ _ _ h k := both h k
  scAllN _ _ _ h := h
  scAllS _ _ _ h := h
  arBot := rfl
  arEq _ _ := rfl
  arMem _ _ := rfl
  arImp _ _ h k := both h k
  arAllN _ h := h
  perACA _ := rfl
  perBot := rfl
  perEq _ _ := rfl
  perImp _ _ h k := both h k
  perAllN _ h := h
  numUpN _ := rfl
  numUpS _ := rfl
  numAt0 _ := rfl
  numAtSucc _ _ := rfl
  numAtS _ _ := rfl
  numStep0 := rfl
  numStepSucc _ := rfl
  numLift0 _ := rfl
  numLiftSucc _ _ _ _ h k := Eq.trans k (congrArg Term.up h)
  numLiftS _ _ _ h := h
  setUpN _ := rfl
  setUpS _ := rfl
  setAtN _ _ := rfl
  setAt0 _ := rfl
  setAtSucc _ _ := rfl
  setStep _ := rfl
  setLiftN _ _ _ h := h
  setLift0 _ := rfl
  setLiftSucc _ _ _ h := congrArg Nat.succ h
  subVar _ _ _ h := h
  subZero _ := rfl
  subSucc _ _ _ h := congrArg Term.succ h
  subAdd _ _ _ _ _ h k := binary Term.add h k
  subMul _ _ _ _ _ h k := binary Term.mul h k
  subBot _ := rfl
  subEq _ _ _ _ _ h k := binary Form.eq h k
  subMem _ _ _ _ _ h k := binary Form.mem h k
  subImp _ _ _ _ _ h k := binary Form.imp h k
  subAllN _ _ _ h := congrArg Form.allN h
  subAllS _ _ _ h := congrArg Form.allS h
  mapNil _ := rfl
  mapCons _ _ _ _ _ h k := binary List.cons h k
  memHead _ _ := .head _
  memTail _ _ _ h := .tail _ h
  lawRefl _ := rfl
  lawInj _ _ := rfl
  lawNz _ := rfl
  lawAdd0 _ := rfl
  lawAddS _ _ := rfl
  lawMul0 _ := rfl
  lawMulS _ _ := rfl
  checkHyp _ g p h := @decide_eq_true _ (decHyp p g) h
  checkLaw _ _ _ _ h := decide_eq_true h
  checkIntro _ _ _ _ _ h k := both h k
  checkApp _ _ _ _ _ _ h k l := both (both h k) l
  checkDne _ _ _ _ h := h
  checkGenN m _ p d _ e h := Eq.mp (congrArg (fun g => check m g p d = true) e) h
  checkGenS _ p d _ e h := both (show decide (Theory.aca0 = .aca0) = true from rfl)
    (Eq.mp (congrArg (fun g => check .aca0 g p d = true) e) h)
  checkSpecN _ _ _ _ _ _ h e k := both (both h (decide_eq_true e)) k
  checkSpecS _ _ _ _ _ e k := both (both (decide_eq_true rfl) (decide_eq_true e)) k
  checkSubst m g _ _ _ _ _ d _ h e k f l :=
    both (both (both h (decide_eq_true e)) k)
      (Eq.mp (congrArg (fun u => check m g u d = true) f) l)
  makeNeg _ := rfl
  makeConj p _ _ _ h k := Eq.trans k (congrArg (fun u => (Form.imp p u).neg) h)
  makeIff _ _ _ h := h
  shapeInd p _ _ _ h k l :=
    binary Form.imp h (binary Form.imp
      (Eq.trans l (congrArg (fun w => Form.allN (.imp p w)) k)) rfl)
  stepBinder _ _ := rfl
  shapeComp _ _ _ _ _ h k l r := Eq.trans r (congrArg (fun x => (Form.allS x).neg)
    (Eq.trans l (congrArg (fun b => (Form.allN b).neg)
      (Eq.trans k (congrArg (fun u => Form.iff (.mem (.var 0) 0) u) h)))))
  checkInd _ _ _ _ h k e := both (both h k) (decide_eq_true e)
  checkComp _ _ _ h e := both (both (decide_eq_true rfl) h) (decide_eq_true e)
  acceptClosed _ _ _ h k l := both (both h k) l

end Peanis.Self

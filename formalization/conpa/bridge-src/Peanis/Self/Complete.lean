import Peanis.Self.Lift

/- Construct each successful computation in *every* model of the program.
   Taking the model of finite derivations gives operational completeness. -/
namespace Peanis.Self.Closed

variable {J : Relations}

private theorem parts {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem less (C : Closed J) (i n : Nat) (h : i < n) : J.lt i n := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => exact C.lessZero n
    | succ i => exact C.lessSucc i n (ih i (Nat.lt_of_succ_lt_succ h))

theorem scoped_term (C : Closed J) (n : Nat) (t : Term) (h : t.scoped n) :
    J.scopeT n t := by
  induction t with
  | var i => exact C.scVar n i (C.less i n (of_decide_eq_true h))
  | zero => exact C.scZero n
  | succ a ih => exact C.scSucc n a (ih h)
  | add a b ia ib => exact C.scAdd n a b (ia (parts h).1) (ib (parts h).2)
  | mul a b ia ib => exact C.scMul n a b (ia (parts h).1) (ib (parts h).2)

theorem scoped_form (C : Closed J) (n k : Nat) (p : Form) (h : p.scoped n k) :
    J.scopeF n k p := by
  induction p generalizing n k with
  | bot => exact C.scBot n k
  | eq a b =>
    exact C.scEq n k a b (C.scoped_term n a (parts h).1) (C.scoped_term n b (parts h).2)
  | mem a i =>
    exact C.scMem n k a i (C.scoped_term n a (parts h).1)
      (C.less i k (of_decide_eq_true (parts h).2))
  | imp a b ia ib => exact C.scImp n k a b (ia n k (parts h).1) (ib n k (parts h).2)
  | allN p ih => exact C.scAllN n k p (ih _ _ h)
  | allS p ih => exact C.scAllS n k p (ih _ _ h)

theorem arithmetic (C : Closed J) (p : Form) (h : p.arith) : J.arith p := by
  induction p with
  | bot => exact C.arBot
  | eq a b => exact C.arEq a b
  | mem a i => exact C.arMem a i
  | imp a b ia ib => exact C.arImp a b (ia (parts h).1) (ib (parts h).2)
  | allN p ih => exact C.arAllN p (ih h)
  | allS => exact nomatch h

theorem permitted (C : Closed J) (m : Theory) (p : Form) (h : m.permits p) :
    J.perm m p := by
  cases m with
  | aca0 => exact C.perACA p
  | pa =>
    induction p with
    | bot => exact C.perBot
    | eq a b => exact C.perEq a b
    | mem | allS => exact nomatch h
    | imp a b ia ib => exact C.perImp a b (ia (parts h).1) (ib (parts h).2)
    | allN p ih => exact C.perAllN p (ih h)

private theorem substTermAux (C : Closed J) (r : Action)
    (lookup : ∀ i, J.num r i (r.denote.num i)) (a : Term) :
    J.subT r a (a.sub r.denote.num) := by
  induction a with
  | var i => exact C.subVar r i _ (lookup i)
  | zero => exact C.subZero r
  | succ a ih => exact C.subSucc r a _ ih
  | add a b ia ib => exact C.subAdd r a b _ _ ia ib
  | mul a b ia ib => exact C.subMul r a b _ _ ia ib

theorem lookup_number (C : Closed J) (r : Action) (i : Nat) :
    J.num r i (r.denote.num i) := by
  induction r generalizing i with
  | upN => exact C.numUpN i
  | upS => exact C.numUpS i
  | atN a =>
    cases i with
    | zero => exact C.numAt0 a
    | succ i => exact C.numAtSucc a i
  | atS j => exact C.numAtS j i
  | step =>
    cases i with
    | zero => exact C.numStep0
    | succ i => exact C.numStepSucc i
  | liftN r ih =>
    cases i with
    | zero => exact C.numLift0 r
    | succ i =>
      exact C.numLiftSucc r i _ _ (ih i) (C.substTermAux .upN C.numUpN (r.denote.num i))
  | liftS r ih => exact C.numLiftS r i _ (ih i)

theorem lookup_set (C : Closed J) (r : Action) (i : Nat) :
    J.setAt r i (r.denote.set i) := by
  induction r generalizing i with
  | upN => exact C.setUpN i
  | upS => exact C.setUpS i
  | atN a => exact C.setAtN a i
  | atS j =>
    cases i with
    | zero => exact C.setAt0 j
    | succ i => exact C.setAtSucc j i
  | step => exact C.setStep i
  | liftN r ih => exact C.setLiftN r i _ (ih i)
  | liftS r ih =>
    cases i with
    | zero => exact C.setLift0 r
    | succ i => exact C.setLiftSucc r i _ (ih i)

theorem subst_term (C : Closed J) (r : Action) (a : Term) :
    J.subT r a (a.sub r.denote.num) :=
  C.substTermAux r (C.lookup_number r) a

theorem subst_form (C : Closed J) (r : Action) (p : Form) :
    J.subF r p (p.sub r.denote) := by
  induction p generalizing r with
  | bot => exact C.subBot r
  | eq a b => exact C.subEq r a b _ _ (C.subst_term r a) (C.subst_term r b)
  | mem a i => exact C.subMem r a i _ _ (C.subst_term r a) (C.lookup_set r i)
  | imp a b ia ib => exact C.subImp r a b _ _ (ia r) (ib r)
  | allN p ih => exact C.subAllN r p _ (ih (.liftN r))
  | allS p ih => exact C.subAllS r p _ (ih (.liftS r))

theorem subst_context (C : Closed J) (r : Action) (g : List Form) :
    J.mapCtx r g (g.map (Form.sub r.denote)) := by
  induction g with
  | nil => exact C.mapNil r
  | cons p g ih => exact C.mapCons r p g _ _ (C.subst_form r p) ih

theorem membership (C : Closed J) (p : Form) (g : List Form) (h : p ∈ g) :
    J.member p g := by
  induction h with
  | head g => exact C.memHead p g
  | tail q _ ih => exact C.memTail p q _ ih

theorem statement (C : Closed J) (l : Law) : J.claim l l.claim := by
  cases l with
  | refl a => exact C.lawRefl a
  | injective a b => exact C.lawInj a b
  | nonzero a => exact C.lawNz a
  | addZero a => exact C.lawAdd0 a
  | addSucc a b => exact C.lawAddS a b
  | mulZero a => exact C.lawMul0 a
  | mulSucc a b => exact C.lawMulS a b

theorem induction_form (C : Closed J) (p : Form) : J.indAx p p.inductionAx :=
  C.shapeInd p _ _ _ (C.subst_form (.atN .zero) p) (C.subst_form .step p) (C.stepBinder p _)

theorem equivalence (C : Closed J) (p q : Form) : J.mkIff p q (p.iff q) :=
  C.makeIff p q _ (C.makeConj _ _ _ _ (C.makeNeg _) (C.makeNeg _))

theorem comprehension_form (C : Closed J) (p : Form) : J.compAx p p.comprehension :=
  C.shapeComp p _ _ _ _ (C.subst_form .upS p) (C.equivalence _ _) (C.makeNeg _) (C.makeNeg _)

theorem proof (C : Closed J) (m : Theory) (g : List Form) (p : Form) (d : Proof)
    (h : check m g p d) : J.checks m g p d := by
  induction d generalizing g p with
  | hole => exact nomatch h
  | hyp => exact C.checkHyp m g p (C.membership p g (@of_decide_eq_true _ (decHyp p g) h))
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    cases e
    exact C.checkLaw m g _ l (C.statement l)
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha,hb⟩ := parts h
    exact C.checkIntro m g _ _ d (C.permitted m _ ha) (ih _ _ hb)
  | app q f x ih ik =>
    obtain ⟨hf,hx⟩ := parts h
    obtain ⟨ha,hf⟩ := parts hf
    exact C.checkApp m g p q f x (C.permitted m q ha) (ih _ _ hf) (ik _ _ hx)
  | dne d ih => exact C.checkDne m g p d (ih _ _ h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact C.checkGenN m g _ d _ (C.subst_context .upN g) (ih _ _ h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨he,hd⟩ := parts h
    have e : m = .aca0 := of_decide_eq_true he
    cases e
    exact C.checkGenS g _ d _ (C.subst_context .upS g) (ih _ _ hd)
  | specN q a d ih =>
    obtain ⟨guard,hd⟩ := parts h
    obtain ⟨ok,he⟩ := parts guard
    rw [of_decide_eq_true he]
    exact C.checkSpecN m g _ q a d (C.permitted m q ok) (C.subst_form (.atN a) q) (ih _ _ hd)
  | specS q i d ih =>
    obtain ⟨guard,hd⟩ := parts h
    obtain ⟨ok,he⟩ := parts guard
    have e : m = .aca0 := of_decide_eq_true ok
    cases e
    rw [of_decide_eq_true he]
    exact C.checkSpecS g _ q i d (C.subst_form (.atS i) q) (ih _ _ hd)
  | subst q a b e d ih ik =>
    obtain ⟨h₀,hd⟩ := parts h
    obtain ⟨h₁,hEq⟩ := parts h₀
    obtain ⟨ok,he⟩ := parts h₁
    rw [of_decide_eq_true he]
    exact C.checkSubst m g _ q a b e d _ (C.permitted m q ok)
      (C.subst_form (.atN b) q) (ih _ _ hEq) (C.subst_form (.atN a) q) (ik _ _ hd)
  | ind q =>
    obtain ⟨guard,he⟩ := parts h
    obtain ⟨ok,ar⟩ := parts guard
    rw [of_decide_eq_true he]
    exact C.checkInd m g _ q (C.permitted m q ok) (C.arithmetic q ar) (C.induction_form q)
  | comp q =>
    obtain ⟨guard,he⟩ := parts h
    obtain ⟨ok,ar⟩ := parts guard
    have e : m = .aca0 := of_decide_eq_true ok
    cases e
    rw [of_decide_eq_true he]
    exact C.checkComp g _ q (C.arithmetic q ar) (C.comprehension_form q)

theorem complete (C : Closed J) (m : Theory) (p : Form) (d : Proof)
    (h : accept m p d) : J.accepts m p d := by
  obtain ⟨guard,hd⟩ := parts h
  obtain ⟨scope,ok⟩ := parts guard
  exact C.acceptClosed m p d (C.scoped_form 0 0 p scope)
    (C.permitted m p ok) (C.proof m [] p d hd)

end Peanis.Self.Closed

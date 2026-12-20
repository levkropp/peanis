import Peanis.Conservation.World

/- A set parameter is interpreted by a first-order formula P(x) with an extra
   slot at index zero. It may depend on any of the current number parameters. -/
namespace Peanis.Conservation
set_option genInjectivity false
set_option backward.match.sparseCases false

structure Val where
  num : Nat → Term
  set : Nat → Form
  fo : ∀ i, (set i).firstOrder

namespace Val

def initial : Val := ⟨Term.var, fun _ => .bot, fun _ => rfl⟩

def bind (e : Val) (t : Term) : Val := { e with num := push t e.num }

def bindSet (e : Val) (q : Form) (fo : q.firstOrder) : Val :=
  ⟨e.num, push q e.set, fun i => by
    cases i with
    | zero => exact fo
    | succ j => exact e.fo j⟩

/-- Act on the target parameters. There is an extra binder in each set code. -/
def move (e : Val) (τ : Sub) : Val :=
  ⟨fun i => (e.num i).sub τ.num, fun i => (e.set i).sub τ.liftN,
    fun i => foSub (e.fo i) τ.liftN⟩

def lift (e : Val) := (e.move shift).bind (.var 0)

/-- Act on the source variables. -/
def pull (e : Val) (σ : Sub) : Val :=
  ⟨fun i => (σ.num i).sub e.num, fun i => e.set (σ.set i), fun i => e.fo (σ.set i)⟩

structure Same (e f : Val) : Prop where
  num : ∀ i, e.num i = f.num i
  set : ∀ i, e.set i = f.set i

variable {e f g : Val}

theorem Same.refl (e : Val) : Same e e := ⟨fun _ => rfl, fun _ => rfl⟩

theorem Same.sym (h : Same e f) : Same f e :=
  ⟨fun i => (h.num i).symm, fun i => (h.set i).symm⟩

theorem Same.trans (h : Same e f) (k : Same f g) : Same e g :=
  ⟨fun i => (h.num i).trans (k.num i), fun i => (h.set i).trans (k.set i)⟩

theorem Same.bind (h : Same e f) (t : Term) : Same (e.bind t) (f.bind t) := by
  refine ⟨?_, h.set⟩
  intro i
  cases i with
  | zero => rfl
  | succ j => exact h.num j

theorem Same.bindSet (h : Same e f) (q : Form) (fo : q.firstOrder) :
    Same (e.bindSet q fo) (f.bindSet q fo) := by
  refine ⟨h.num, ?_⟩
  intro i
  cases i with
  | zero => rfl
  | succ j => exact h.set j

theorem Same.move (h : Same e f) (τ : Sub) : Same (e.move τ) (f.move τ) :=
  ⟨fun i => congrArg (Term.sub τ.num) (h.num i),
   fun i => congrArg (Form.sub τ.liftN) (h.set i)⟩

theorem Same.lift (h : Same e f) : Same e.lift f.lift := (h.move shift).bind _

theorem moveId (e : Val) : Same (e.move unitSub) e :=
  ⟨fun _ => termId _, fun i => (formExt (e.set i) liftId).trans (formId _)⟩

theorem moveComp (e : Val) (σ τ : Sub) :
    Same ((e.move σ).move τ) (e.move (compose σ τ)) :=
  ⟨fun _ => termComp _ _ _, fun i => (formComp (e.set i) σ.liftN τ.liftN).trans
    (formExt _ (liftComp σ τ))⟩

theorem moveBind (e : Val) (t : Term) (τ : Sub) :
    Same ((e.bind t).move τ) ((e.move τ).bind (t.sub τ.num)) := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  cases i <;> rfl

theorem moveBindSet (e : Val) (p : Form) (fo : p.firstOrder) (τ : Sub) :
    Same ((e.bindSet p fo).move τ) ((e.move τ).bindSet (p.sub τ.liftN) (foSub fo _)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i
  cases i <;> rfl

theorem moveExt (e : Val) {σ τ : Sub} (h : Agrees σ τ) :
    Same (e.move σ) (e.move τ) := by
  refine ⟨fun _ => termExt _ h.num, fun i => formExt _ ⟨?_, h.set⟩⟩
  intro j
  cases j with
  | zero => rfl
  | succ k => exact congrArg Term.up (h.num k)

theorem moveLift (e : Val) (τ : Sub) :
    Same (e.lift.move τ.liftN) (e.move τ).lift := by
  have h : Agrees (compose shift τ.liftN) (compose τ shift) := ⟨fun _ => rfl, fun _ => rfl⟩
  exact (moveBind _ _ _).trans (((moveComp e shift τ.liftN).trans
    ((moveExt e h).trans (moveComp e τ shift).sym)).bind _)

theorem moveInst (e : Val) (t : Term) : Same (e.lift.move (inst t)) (e.bind t) := by
  have h : Agrees (compose shift (inst t)) unitSub := ⟨fun _ => rfl, fun _ => rfl⟩
  exact (moveBind _ _ _).trans (((moveComp e shift (inst t)).trans
    ((moveExt e h).trans (moveId e))).bind _)

theorem moveInc (e : Val) :
    Same (e.lift.move inc) ((e.move shift).bind (.succ (.var 0))) := by
  have h : Agrees (compose shift inc) shift := ⟨fun _ => rfl, fun _ => rfl⟩
  exact (moveBind _ _ _).trans (((moveComp e shift inc).trans (moveExt e h)).bind _)

theorem pullMove (e : Val) (σ τ : Sub) :
    Same ((e.move τ).pull σ) ((e.pull σ).move τ) :=
  ⟨fun i => (termComp (σ.num i) e.num τ.num).symm, fun _ => rfl⟩

theorem pullBind (e : Val) (σ : Sub) (t : Term) :
    Same ((e.bind t).pull σ.liftN) ((e.pull σ).bind t) := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  cases i with
  | zero => rfl
  | succ j => exact termComp (σ.num j) shift.num (e.bind t).num

theorem pullBindSet (e : Val) (σ : Sub) (q : Form) (fo : q.firstOrder) :
    Same ((e.bindSet q fo).pull σ.liftS) ((e.pull σ).bindSet q fo) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i
  cases i <;> rfl

theorem pullLift (e : Val) (σ : Sub) : Same (e.lift.pull σ.liftN) (e.pull σ).lift :=
  (pullBind _ σ _).trans ((pullMove e σ shift).bind _)

theorem pullInst (e : Val) (t : Term) :
    Same (e.pull (inst t)) (e.bind (t.sub e.num)) := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  cases i <;> rfl

theorem pullSet (e : Val) (i : Nat) :
    Same (e.pull { set := push i id }) (e.bindSet (e.set i) (e.fo i)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro j
  cases j <;> rfl

theorem pullUp (e : Val) (t : Term) : Same ((e.bind t).pull shift) e :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem pullUpSet (e : Val) (q : Form) (fo : q.firstOrder) :
    Same ((e.bindSet q fo).pull { set := Nat.succ }) e := ⟨fun _ => rfl, fun _ => rfl⟩

theorem pullInc (e : Val) : Same (e.lift.pull inc) (e.lift.move inc) := by
  apply Same.trans _ (moveInc e).sym
  refine ⟨?_, fun _ => rfl⟩
  intro j
  cases j <;> rfl

end Val

/-- Interpretation of arithmetical formulas. The allS branch is never used
    to reify a proof, because reification requires arithmetical syntax. -/
def ground (e : Val) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub e.num) (b.sub e.num)
  | .mem t i => (e.set i).atN (t.sub e.num)
  | .imp a b => .imp (ground e a) (ground e b)
  | .allN p => .allN (ground e.lift p)
  | .allS _ => .bot

theorem groundFO (e : Val) (p : Form) : (ground e p).firstOrder := by
  induction p generalizing e with
  | imp _ _ ih ik => exact both (ih e) (ik e)
  | allN _ ih => exact ih e.lift
  | mem t i => exact foSub (e.fo i) (inst _)
  | _ => rfl

theorem groundSame {e f : Val} (h : Val.Same e f) (p : Form) :
    ground e p = ground f p := by
  induction p generalizing e f with
  | eq a b => exact binary Form.eq (termExt a h.num) (termExt b h.num)
  | mem t i => exact binary Form.atN (h.set i) (termExt t h.num)
  | imp _ _ ih ik => exact binary Form.imp (ih h) (ik h)
  | allN _ ih => exact congrArg Form.allN (ih h.lift)
  | _ => rfl

theorem groundMove (e : Val) (p : Form) (τ : Sub) :
    (ground e p).sub τ = ground (e.move τ) p := by
  induction p generalizing e τ with
  | eq a b => exact binary Form.eq (termComp a e.num τ.num) (termComp b e.num τ.num)
  | mem a i =>
    exact (atMove (e.set i) (a.sub e.num) τ).trans
      (congrArg (Form.atN ((e.set i).sub τ.liftN)) (termComp a e.num τ.num))
  | imp _ _ ih ik => exact binary Form.imp (ih e τ) (ik e τ)
  | allN q ih =>
    exact congrArg Form.allN ((ih e.lift τ.liftN).trans (groundSame (Val.moveLift e τ) q))
  | _ => rfl

theorem groundPull (e : Val) (p : Form) (σ : Sub) :
    ground e (p.sub σ) = ground (e.pull σ) p := by
  induction p generalizing e σ with
  | eq a b => exact binary Form.eq (termComp a σ.num e.num) (termComp b σ.num e.num)
  | mem a i => exact congrArg (Form.atN (e.set (σ.set i))) (termComp a σ.num e.num)
  | imp _ _ ih ik => exact binary Form.imp (ih e σ) (ik e σ)
  | allN q ih =>
    exact congrArg Form.allN ((ih e.lift σ.liftN).trans (groundSame (Val.pullLift e σ) q))
  | _ => rfl

theorem groundBind (e : Val) (p : Form) (τ : Sub) (t : Term) :
    ((ground e.lift p).sub τ.liftN).atN t = ground ((e.move τ).bind t) p := by
  have h := (groundMove e.lift p τ.liftN).trans (groundSame (Val.moveLift e τ) p)
  rw [h]
  exact (groundMove _ p (inst t)).trans (groundSame (Val.moveInst (e.move τ) t) p)

theorem groundId (p : Form) (fo : p.firstOrder) : ground .initial p = p := by
  induction p with
  | bot => rfl
  | mem | allS => exact nomatch fo
  | eq a b => exact binary Form.eq (termId a) (termId b)
  | imp _ _ ia ib => exact binary Form.imp (ia (parts fo).1) (ib (parts fo).2)
  | allN q ih =>
    have same : Val.Same Val.initial.lift Val.initial := by
      refine ⟨?_, fun _ => rfl⟩
      intro i
      cases i <;> rfl
    exact congrArg Form.allN ((groundSame same q).trans (ih fo))

end Peanis.Conservation

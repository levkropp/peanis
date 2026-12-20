import Peanis.Kernel

/- Algebra of simultaneous substitutions. All equalities of functions below
   are pointwise. No extensionality axiom is used in the proof transformer. -/
namespace Peanis.Conservation
set_option backward.match.sparseCases false

theorem parts {a b : Bool} (ok : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

theorem both {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem binary {A B C : Type} (f : A → B → C) {a b : A} {x y : B}
    (h : a = b) (k : x = y) : f a x = f b y :=
  congr (congrArg f h) k

def unitSub : Sub := {}
def shift : Sub := { num := fun i => .var (i+1) }
def inst (t : Term) : Sub := { num := push t Term.var }
def inc : Sub := { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
def compose (σ τ : Sub) : Sub :=
  { num := fun i => (σ.num i).sub τ.num, set := fun i => τ.set (σ.set i) }

theorem termExt (a : Term) {u v : Nat → Term} (h : ∀ i, u i = v i) :
    a.sub u = a.sub v := by
  induction a with
  | var i => exact h i
  | zero => rfl
  | succ t ih => exact congrArg Term.succ ih
  | add _ _ ih ik => exact binary Term.add ih ik
  | mul _ _ ih ik => exact binary Term.mul ih ik

theorem termId (a : Term) : a.sub Term.var = a := by
  induction a with
  | var | zero => rfl
  | succ _ ih => exact congrArg Term.succ ih
  | add _ _ ih ik => exact binary Term.add ih ik
  | mul _ _ ih ik => exact binary Term.mul ih ik

theorem termComp (a : Term) (u v : Nat → Term) :
    (a.sub u).sub v = a.sub (fun i => (u i).sub v) := by
  induction a with
  | var | zero => rfl
  | succ _ ih => exact congrArg Term.succ ih
  | add _ _ ih ik => exact binary Term.add ih ik
  | mul _ _ ih ik => exact binary Term.mul ih ik

theorem upLift (a : Term) (σ : Sub) : a.up.sub σ.liftN.num = (a.sub σ.num).up :=
  (termComp a shift.num σ.liftN.num).trans (termComp a σ.num shift.num).symm

theorem upDrop (a t : Term) : a.up.sub (inst t).num = a :=
  (termComp a shift.num (inst t).num).trans (termId a)

theorem upInc (a : Term) : a.up.sub inc.num = a.up :=
  termComp a shift.num inc.num

structure Agrees (σ τ : Sub) : Prop where
  num : ∀ i, σ.num i = τ.num i
  set : ∀ i, σ.set i = τ.set i

theorem formExt (p : Form) {σ τ : Sub} (h : Agrees σ τ) : p.sub σ = p.sub τ := by
  induction p generalizing σ τ with
  | bot => rfl
  | eq a b => exact binary Form.eq (termExt a h.num) (termExt b h.num)
  | mem a i => exact binary Form.mem (termExt a h.num) (h.set i)
  | imp _ _ ih ik => exact binary Form.imp (ih h) (ik h)
  | allN _ ih =>
    apply congrArg Form.allN
    apply ih
    refine ⟨?_, h.set⟩
    intro i
    cases i with
    | zero => rfl
    | succ j => exact congrArg Term.up (h.num j)
  | allS _ ih =>
    apply congrArg Form.allS
    apply ih
    refine ⟨h.num, ?_⟩
    intro i
    cases i with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (h.set j)

theorem liftComp (σ τ : Sub) :
    Agrees (compose σ.liftN τ.liftN) (compose σ τ).liftN := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  cases i with
  | zero => rfl
  | succ j => exact upLift (σ.num j) τ

theorem formComp (p : Form) (σ τ : Sub) :
    (p.sub σ).sub τ = p.sub (compose σ τ) := by
  induction p generalizing σ τ with
  | bot => rfl
  | eq a b => exact binary Form.eq (termComp a σ.num τ.num) (termComp b σ.num τ.num)
  | mem a i => exact congrArg (fun x => Form.mem x (τ.set (σ.set i))) (termComp a σ.num τ.num)
  | imp _ _ ih ik => exact binary Form.imp (ih σ τ) (ik σ τ)
  | allN p ih =>
    exact congrArg Form.allN ((ih σ.liftN τ.liftN).trans (formExt p (liftComp σ τ)))
  | allS p ih =>
    have h : Agrees (compose σ.liftS τ.liftS) (compose σ τ).liftS := by
      refine ⟨fun _ => rfl, ?_⟩
      intro i
      cases i <;> rfl
    exact congrArg Form.allS ((ih σ.liftS τ.liftS).trans (formExt p h))

theorem liftId : Agrees unitSub.liftN unitSub := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  cases i <;> rfl

theorem formId (p : Form) : p.sub unitSub = p := by
  induction p with
  | bot => rfl
  | eq a b => exact binary Form.eq (termId a) (termId b)
  | mem a i => exact congrArg (fun x => Form.mem x i) (termId a)
  | imp _ _ ih ik => exact binary Form.imp ih ik
  | allN p ih => exact congrArg Form.allN ((formExt p liftId).trans ih)
  | allS p ih =>
    have h : Agrees unitSub.liftS unitSub := by
      refine ⟨fun _ => rfl, ?_⟩
      intro i
      cases i <;> rfl
    exact congrArg Form.allS ((formExt p h).trans ih)

theorem atMove (p : Form) (t : Term) (σ : Sub) :
    (p.atN t).sub σ = (p.sub σ.liftN).atN (t.sub σ.num) := by
  have h : Agrees (compose (inst t) σ) (compose σ.liftN (inst (t.sub σ.num))) := by
    refine ⟨?_, fun _ => rfl⟩
    intro i
    cases i with
    | zero => rfl
    | succ j => exact (upDrop (σ.num j) _).symm
  exact (formComp p (inst t) σ).trans ((formExt p h).trans
    (formComp p σ.liftN (inst (t.sub σ.num))).symm)

theorem stepMove (p : Form) (σ : Sub) :
    p.step.sub σ.liftN = (p.sub σ.liftN).step := by
  have h : Agrees (compose inc σ.liftN) (compose σ.liftN inc) := by
    refine ⟨?_, fun _ => rfl⟩
    intro i
    cases i with
    | zero => rfl
    | succ j => exact (upInc (σ.num j)).symm
  exact (formComp p inc σ.liftN).trans ((formExt p h).trans
    (formComp p σ.liftN inc).symm)

theorem indMove (p : Form) (σ : Sub) :
    p.inductionAx.sub σ = (p.sub σ.liftN).inductionAx := by
  change Form.imp ((p.atN .zero).sub σ)
    (.imp (.allN (.imp (p.sub σ.liftN) (p.step.sub σ.liftN))) (.allN (p.sub σ.liftN))) = _
  rw [atMove, stepMove]
  rfl

theorem openFresh (p : Form) (σ : Sub) :
    (p.sub (compose σ shift).liftN).atN (.var 0) = p.sub σ.liftN := by
  apply (formComp p (compose σ shift).liftN (inst (.var 0))).trans
  apply formExt
  refine ⟨?_, fun _ => rfl⟩
  intro i
  cases i with
  | zero => rfl
  | succ j => exact upDrop (σ.num j).up _

theorem foMove (p : Form) (σ : Sub) : (p.sub σ).firstOrder = p.firstOrder := by
  induction p generalizing σ with
  | allN _ ih => exact ih σ.liftN
  | imp _ _ ih ik => exact binary Bool.and (ih σ) (ik σ)
  | _ => rfl

theorem arMove (p : Form) (σ : Sub) : (p.sub σ).arith = p.arith := by
  induction p generalizing σ with
  | allN _ ih => exact ih σ.liftN
  | imp _ _ ih ik => exact binary Bool.and (ih σ) (ik σ)
  | _ => rfl

theorem foAr {p : Form} (h : p.firstOrder) : p.arith := by
  induction p with
  | allN _ ih => exact ih h
  | imp _ _ ia ib => exact both (ia (parts h).1) (ib (parts h).2)
  | allS | mem => exact nomatch h
  | _ => rfl

end Peanis.Conservation

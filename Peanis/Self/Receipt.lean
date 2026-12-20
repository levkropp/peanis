import Peanis.Self

/- Proof-carrying execution of Horn clauses. A receipt records only a
   path into the program, instantiations, and applications. Replaying it
   produces a derivation, with the rules read from the literal program. -/
namespace Peanis.Self
set_option genInjectivity false

inductive Address where
  | here
  | left (rest : Address)
  | right (rest : Address)
  deriving Repr

def Address.select (path : Address) (p : Program) : Option { c // Includes c p } :=
  match path, p with
  | .here, .rule c => some ⟨c,.here⟩
  | .left i, .join l _ => (i.select l).map (fun c => ⟨c.val,.left c.property⟩)
  | .right i, .join _ r => (i.select r).map (fun c => ⟨c.val,.right c.property⟩)
  | .here, .join .. | .left _, .rule _ | .right _, .rule _ => none

theorem Includes.address {c : Clause} {p : Program} (h : Includes c p) :
    ∃ a : Address, a.select p = some ⟨c,h⟩ := by
  induction h with
  | here => exact ⟨.here,rfl⟩
  | left _ ih =>
    obtain ⟨a,e⟩ := ih
    exact ⟨.left a,by rw [Address.select,e]; rfl⟩
  | right _ ih =>
    obtain ⟨a,e⟩ := ih
    exact ⟨.right a,by rw [Address.select,e]; rfl⟩

inductive Receipt where
  | start (a : Address)
  | bind (prior : Receipt) (value : Tree)
  | use (prior premise : Receipt)
  deriving Repr

structure Progress (p : Program) (initial : Nat → Tree) where
  clause : Clause
  env : Nat → Tree
  valid : Steps p initial clause env

namespace Progress
variable {p : Program} {σ : Nat → Tree}

def start (p : Program) (σ : Nat → Tree) (a : Address) : Option (Progress p σ) :=
  (a.select p).map (fun c => ⟨c.val,σ,.start c.property⟩)

def bind (s : Progress p σ) (v : Tree) : Option (Progress p σ) :=
  match s with
  | ⟨.bind c,τ,h⟩ => some ⟨c,push v τ,.specialize v h⟩
  | ⟨.head _,_,_⟩ | ⟨.need ..,_,_⟩ => none

def use (s prem : Progress p σ) : Option (Progress p σ) :=
  match s, prem with
  | ⟨.need a c,τ,h⟩, ⟨.head b,δ,k⟩ =>
    if e : a.symbol = b.symbol then
      if f : a.key.eval τ = b.key.eval δ then some ⟨c,τ,.discharge h k e f⟩
      else none
    else none
  | ⟨.head _,_,_⟩, _ | ⟨.bind _,_,_⟩, _
  | ⟨.need ..,_,_⟩, ⟨.need ..,_,_⟩ | ⟨.need ..,_,_⟩, ⟨.bind _,_,_⟩ => none

def matchesGoal (s : Progress p σ) (i : Nat) (x : Tree) : Bool :=
  match s.clause with
  | .head a => decide (i = a.symbol) && decide (x = a.key.eval s.env)
  | .need .. | .bind _ => false

theorem sound (s : Progress p σ) (i : Nat) (x : Tree) (h : s.matchesGoal i x) :
    Runs p σ i x := by
  obtain ⟨c,δ,d⟩ := s
  cases c with
  | need | bind => exact nomatch h
  | head a =>
    have parts {u v : Bool} (e : (u && v) = true) : u ∧ v := by
      cases u <;> cases v <;> first | exact ⟨rfl,rfl⟩ | contradiction
    change (decide (i = a.symbol) && decide (x = a.key.eval δ)) = true at h
    exact ⟨a,δ,d,of_decide_eq_true (parts h).1,of_decide_eq_true (parts h).2⟩
end Progress

def Receipt.replay (p : Program) (σ : Nat → Tree) : Receipt → Option (Progress p σ)
  | .start a => Progress.start p σ a
  | .bind w v => do (← w.replay p σ).bind v
  | .use w v => do (← w.replay p σ).use (← v.replay p σ)

theorem Steps.receipt {p : Program} {σ : Nat → Tree} {c τ} (d : Steps p σ c τ) :
    ∃ r : Receipt, r.replay p σ = some ⟨c,τ,d⟩ := by
  induction d with
  | start h =>
    obtain ⟨a,e⟩ := h.address
    exact ⟨.start a,by rw [Receipt.replay,Progress.start,e]; rfl⟩
  | specialize v _ ih =>
    obtain ⟨w,e⟩ := ih
    exact ⟨.bind w v,by rw [Receipt.replay,e]; rfl⟩
  | @discharge a c τ b δ h k e f ih ik =>
    obtain ⟨w,ew⟩ := ih
    obtain ⟨v,ev⟩ := ik
    refine ⟨.use w v,?_⟩
    rw [Receipt.replay,ew,ev]
    change Progress.use ⟨.need a c,τ,h⟩ ⟨.head b,δ,k⟩ = _
    rw [Progress.use,dif_pos e,dif_pos f]

def Receipt.verifies (p : Program) (σ : Nat → Tree) (i : Nat) (x : Tree) (w : Receipt) : Bool :=
  match w.replay p σ with
  | some s => s.matchesGoal i x
  | none => false

theorem receipts_iff (p : Program) (σ : Nat → Tree) (i : Nat) (x : Tree) :
    (∃ w : Receipt, w.verifies p σ i x = true) ↔ Runs p σ i x := by
  constructor
  · rintro ⟨w,h⟩
    unfold Receipt.verifies at h
    cases e : w.replay p σ with
    | none => rw [e] at h; contradiction
    | some s => rw [e] at h; exact s.sound i x h
  · rintro ⟨a,τ,d,rfl,rfl⟩
    obtain ⟨w,e⟩ := d.receipt
    refine ⟨w,?_⟩
    rw [Receipt.verifies,e]
    change (decide (a.symbol = a.symbol) && decide (a.key.eval τ = a.key.eval τ)) = true
    rw [decide_eq_true rfl,decide_eq_true rfl]
    rfl

def seed : Nat → Tree := fun _ => .num 0
def request (m : Theory) (p : Form) (d : Proof) : Tree :=
  .pair (.pair (codeM m) (codeF p)) (codeD d)

def verify (m : Theory) (p : Form) (d : Proof) (w : Receipt) :=
  w.verifies program seed question.symbol (request m p d)

theorem verify_iff (m : Theory) (p : Form) (d : Proof) :
    (∃ w, verify m p d w = true) ↔ accept m p d = true :=
  (receipts_iff program seed question.symbol (request m p d)).trans (accept_runs seed m p d)

end Peanis.Self

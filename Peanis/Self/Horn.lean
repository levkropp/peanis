import Peanis.Self.Coding

/- Finite Horn programs. A relation has an input tuple and at most one
   output. This separation is only for execution. Its logical meaning is
   membership of a single code in the interpretation of the relation. -/
namespace Peanis.Self
set_option genInjectivity false

abbrev Rel (A : Type) := Nat → A → Prop

structure Atom where
  symbol : Nat
  input : Code
  output : Option Code := none
  deriving Repr

def Atom.key (a : Atom) : Code :=
  match a.output with
  | none => a.input
  | some v => .pair a.input v

def Atom.form (a : Atom) : Form :=
  .mem (Analysis.pair (numeral a.symbol) a.key.term) 0

inductive Clause where
  | head (a : Atom)
  | need (a : Atom) (rest : Clause)
  | bind (rest : Clause)
  deriving Repr

inductive Program where
  | rule (c : Clause)
  | join (left right : Program)
  deriving Repr

def Clause.form : Clause → Form
  | .head a => a.form
  | .need a c => .imp a.form c.form
  | .bind c => .allN c.form

def Program.assumeAll (goal : Form) : Program → Form
  | .rule c => .imp c.form goal
  | .join a b => a.assumeAll (b.assumeAll goal)

/-- Every interpretation closed under the rules must contain the answer.
    The only set bound by the formula is the set of tagged judgments. -/
def Program.query (p : Program) (q : Atom) := Form.allS (p.assumeAll q.form)

variable {A : Type} [Algebra A]

def Atom.sat (R : Rel A) (σ : Nat → A) (a : Atom) : Prop :=
  R a.symbol (a.key.eval σ)

def Clause.sat (R : Rel A) (σ : Nat → A) : Clause → Prop
  | .head a => a.sat R σ
  | .need a c => a.sat R σ → c.sat R σ
  | .bind c => ∀ v, c.sat R (push v σ)

def Program.sat (R : Rel A) (σ : Nat → A) : Program → Prop
  | .rule c => c.sat R σ
  | .join a b => a.sat R σ ∧ b.sat R σ

def interpretation (X : Nat → Prop) : Rel Nat :=
  fun i v => ¬¬ X (pairing (index i) v)

theorem Atom.correct (ρ : Env) (a : Atom) :
    Holds ρ a.form ↔ a.sat (interpretation (ρ.set 0)) ρ.num := by
  change (¬¬ ρ.set 0 (pairing ((numeral a.symbol).eval ρ) (a.key.term.eval ρ))) ↔
    ¬¬ ρ.set 0 (pairing (index a.symbol) (a.key.eval ρ.num))
  rw [eval_num, Code.corresponds]

theorem Clause.correct (ρ : Env) (c : Clause) :
    Holds ρ c.form ↔ c.sat (interpretation (ρ.set 0)) ρ.num := by
  induction c generalizing ρ with
  | head a => exact a.correct ρ
  | need a _ ih => exact imp_congr (a.correct ρ) (ih ρ)
  | bind _ ih => exact forall_congr' (fun v => ih (ρ.withN v))

theorem Program.correct (ρ : Env) (goal : Form) (p : Program) :
    Holds ρ (p.assumeAll goal) ↔ (p.sat (interpretation (ρ.set 0)) ρ.num → Holds ρ goal) := by
  induction p generalizing goal with
  | rule c => exact imp_congr (c.correct ρ) Iff.rfl
  | join a b ia ib =>
    constructor
    · intro h hs
      exact (ib goal).mp ((ia _).mp h hs.1) hs.2
    · intro h
      exact (ia _).mpr (fun ha => (ib goal).mpr (fun hb => h ⟨ha,hb⟩))

/-- Interpret an arbitrary relation using one set. Double negation here is
    essential: interpreting membership must not decide arbitrary predicates. -/
def graph (R : Rel Nat) (z : Nat) : Prop :=
  ∀ i x, z = pairing (index i) x → R i x

theorem graph_correct (R : Rel Nat) (i v : Nat) :
    interpretation (graph R) i v ↔ ¬¬ R i v := by
  constructor
  · exact fun h k => h (fun g => k (g i v rfl))
  · intro h k
    apply h
    intro r
    apply k
    intro j w e
    obtain ⟨e₁,e₂⟩ := pairing_inj e
    cases index_inj e₁
    cases e₂
    exact r

private theorem lift_clause (c : Clause) (R : Rel Nat) (σ : Nat → Nat) :
    (¬¬ c.sat R σ) → c.sat (interpretation (graph R)) σ := by
  induction c generalizing σ with
  | head a => exact (graph_correct R _ _).mpr
  | need a c ih =>
    intro h h₁
    apply ih
    intro k
    exact h (fun f => (graph_correct R _ _).mp h₁ (fun u => k (f u)))
  | bind c ih =>
    intro h v
    exact ih _ (fun k => h (fun f => k (f v)))

private theorem lift_program (p : Program) (R : Rel Nat) (σ : Nat → Nat) :
    p.sat R σ → p.sat (interpretation (graph R)) σ := by
  induction p with
  | rule c => exact fun h => lift_clause c R σ (fun k => k h)
  | join a b ia ib => exact fun h => ⟨ia h.1,ib h.2⟩

theorem Program.intro (p : Program) (q : Atom) (ρ : Env)
    (h : ∀ R, p.sat R ρ.num → q.sat R ρ.num) : Holds ρ (p.query q) := by
  intro X
  exact (p.correct (ρ.withS X) _).mpr (fun hp => (q.correct _).mpr (h _ hp))

theorem Program.elim (p : Program) (q : Atom) (ρ : Env) (h : Holds ρ (p.query q))
    (R : Rel Nat) (closed : p.sat R ρ.num) : ¬¬ q.sat R ρ.num := by
  let δ := ρ.withS (graph R)
  have ok := (p.correct δ _).mp (h (graph R)) (lift_program p R _ closed)
  exact (graph_correct R _ _).mp ((q.correct δ).mp ok)

end Peanis.Self

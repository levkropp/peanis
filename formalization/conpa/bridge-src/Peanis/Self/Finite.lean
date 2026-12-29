import Peanis.Self.Horn

/- Operational meaning by finite derivation trees. No fixed point, external
   well-foundedness oracle or search bound occurs in the program's meaning. -/
namespace Peanis.Self

variable {A : Type} [Algebra A]

inductive Includes (c : Clause) : Program → Prop where
  | here : Includes c (.rule c)
  | left : Includes c l → Includes c (.join l r)
  | right : Includes c r → Includes c (.join l r)

inductive Steps (p : Program) (initial : Nat → A) : Clause → (Nat → A) → Prop where
  | start : Includes c p → Steps p initial c initial
  | specialize (x : A) : Steps p initial (.bind c) σ → Steps p initial c (push x σ)
  | discharge : Steps p initial (.need a c) σ → Steps p initial (.head b) τ →
      a.symbol = b.symbol → a.key.eval σ = b.key.eval τ → Steps p initial c σ

def Runs (p : Program) (initial : Nat → A) : Rel A :=
  fun i x => ∃ a σ, Steps p initial (.head a) σ ∧ i = a.symbol ∧ x = a.key.eval σ

theorem Includes.sat {c : Clause} {p : Program} (h : Includes c p) (R : Rel A) (σ) :
    p.sat R σ → c.sat R σ := by
  induction h with
  | here => exact id
  | left _ ih => exact fun hp => ih hp.1
  | right _ ih => exact fun hp => ih hp.2

theorem Steps.sound {p : Program} {initial : Nat → A} {c σ}
    (h : Steps p initial c σ) (R : Rel A) (hp : p.sat R initial) : c.sat R σ := by
  induction h with
  | start member => exact member.sat R _ hp
  | specialize x _ ih => exact ih x
  | @discharge a _ σ b τ _ _ e f ih ik =>
    apply ih
    show R a.symbol (a.key.eval σ)
    rw [e,f]
    exact ik

theorem Runs.sound {p : Program} {σ : Nat → A} {i x}
    (h : Runs p σ i x) (R : Rel A) (hp : p.sat R σ) : R i x := by
  obtain ⟨a,τ,d,rfl,rfl⟩ := h
  exact d.sound R hp

private theorem covered {p : Program} {initial : Nat → A} {c σ}
    (h : Steps p initial c σ) : c.sat (Runs p initial) σ := by
  induction c generalizing σ with
  | head a => exact ⟨a,σ,h,rfl,rfl⟩
  | need a c ih =>
    intro prem
    obtain ⟨b,τ,f,e,g⟩ := prem
    exact ih (.discharge h f e g)
  | bind _ ih => exact fun x => ih (.specialize x h)

theorem runs_closed (p : Program) (σ : Nat → A) : p.sat (Runs p σ) σ := by
  suffices ∀ u : Program, (∀ c, Includes c u → Includes c p) → u.sat (Runs p σ) σ from
    this p (fun _ h => h)
  intro u
  induction u with
  | rule c => exact fun h => covered (.start (h c .here))
  | join l r il ir =>
    exact fun h => ⟨il (fun c i => h c (.left i)),ir (fun c i => h c (.right i))⟩

/-- Constructive semantics of the actual object formula. The reference
    checker will give a decision procedure to remove the outer negations. -/
theorem finite_iff (p : Program) (q : Atom) (ρ : Env) :
    Holds ρ (p.query q) ↔ ¬¬ q.sat (Runs p ρ.num) ρ.num := by
  constructor
  · exact fun h => p.elim q ρ h _ (runs_closed p ρ.num)
  · intro h
    apply stable
    intro k
    apply h
    intro d
    exact k (p.intro q ρ (fun R hp => Runs.sound d R hp))

end Peanis.Self

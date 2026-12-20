import Peanis.Self.Scope
import Peanis.Self.Sound
import Peanis.Self.Complete
import Peanis.Translation

/- PeanisPeanis agreement is an *external* theorem about finite certificates.
   It assumes no soundness or consistency statement inside either calculus. -/
namespace Peanis.Self

variable {A : Type} [Algebra A]

/-- Intermediate checks can use arbitrary contexts and open goals. -/
theorem check_runs (σ : Nat → A) (m : Theory) (g : List Form) (p : Form) (d : Proof) :
    (view (Runs program σ)).checks m g p d ↔ check m g p d = true := by
  constructor
  · intro h
    apply (realize_checks (A := A) reference m g p d).mp
    exact Runs.sound h _ (realize_closed reference closed_reference σ)
  · exact (closed_view (runs_closed program σ)).proof m g p d

/-- Covers symbolic trees and the actual arithmetic encoding, without an
    upper bound on input size or on the length of the derivation. -/
theorem accept_runs (σ : Nat → A) (m : Theory) (p : Form) (d : Proof) :
    (view (Runs program σ)).accepts m p d ↔ accept m p d = true := by
  constructor
  · intro h
    apply (realize_accepts (A := A) reference m p d).mp
    exact Runs.sound h _ (realize_closed reference closed_reference σ)
  · exact (closed_view (runs_closed program σ)).complete m p d

/-- Even a successful raw computation has to come from well-typed syntax. -/
theorem no_junk (σ : Nat → A) (m p d : A)
    (h : Runs program σ question.symbol (Algebra.fork (Algebra.fork m p) d)) :
    ∃ (u : Theory) (q : Form) (e : Proof),
      m = codeM u ∧ p = codeF q ∧ d = codeD e ∧ accept u q e = true := by
  have ok := h.sound _ (realize_closed reference closed_reference σ)
  obtain ⟨u,q,e,eq,valid⟩ := ok
  obtain ⟨pair,hd⟩ := Algebra.split eq
  obtain ⟨hm,hp⟩ := Algebra.split pair
  exact ⟨u,q,e,hm,hp,hd,valid⟩

def input (ρ : Env) (m : Theory) (p : Form) (d : Proof) : Env :=
  ((ρ.withN (codeM m)).withN (codeF p)).withN (codeD d)

/-- General agreement for the literal two-sorted Peanis formula. This
    includes rejection, holes, ill-scoped goals and both theory modes. -/
theorem agreement (ρ : Env) (m : Theory) (p : Form) (d : Proof) :
    Holds (input ρ m p d) checker ↔ accept m p d = true := by
  let δ := input ρ m p d
  have h := accept_runs δ.num m p d
  constructor
  · intro ok
    have nn := (finite_iff program question δ).mp ok
    exact Decidable.byContradiction (fun k => nn (fun r => k (h.mp r)))
  · exact fun ok => (finite_iff program question δ).mpr (fun k => k (h.mpr ok))

/-- Ordinary surface semantics remains explicitly conditional. -/
theorem ordinary (em : ∀ P : Prop, P ∨ ¬P) (ρ : Env) (m : Theory) (p : Form) (d : Proof) :
    (translate checker).denote (input ρ m p d) ↔ accept m p d = true :=
  (translation_iff em checker _).symm.trans (agreement ρ m p d)

/-- The object predicate may be applied to arbitrary number terms. -/
def atTerms (m p d : Term) : Form :=
  checker.sub { num := push d (push p (push m Term.var)) }

private theorem three (ρ : Env) (m p d : Term) (q : Form) :
    Holds ρ (q.sub { num := push d (push p (push m Term.var)) }) ↔
    Holds (((ρ.withN (m.eval ρ)).withN (p.eval ρ)).withN (d.eval ρ)) q := by
  refine holds_sub q { num := push d (push p (push m Term.var)) } ρ _
    ?_ (fun _ => rfl)
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem application (ρ : Env) (m p d : Term) :
    Holds ρ (atTerms m p d) ↔
    Holds (((ρ.withN (m.eval ρ)).withN (p.eval ρ)).withN (d.eval ρ)) checker :=
  three ρ m p d checker

end Peanis.Self

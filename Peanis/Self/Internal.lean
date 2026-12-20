import Peanis.Self
import Peanis.Self.Represent

/- Internal verification of each finite successful run. This is a theorem
   *in Lean* about individual Peanis proofs. It adds no reflection principle
   or consistency assertion to either theory. -/
namespace Peanis.Self

private theorem term_scope {n s : Nat} (a : Term) (h : a.scoped n) (σ : Nat → Term)
    (ok : ∀ i, i < n → (σ i).scoped s) : (a.sub σ).scoped s := by
  induction a with
  | zero => rfl
  | var i => exact ok i (of_decide_eq_true h)
  | succ _ ih => exact ih h
  | add _ _ ih ik | mul _ _ ih ik =>
    exact Conservation.both (ih (Conservation.parts h).1) (ik (Conservation.parts h).2)

private theorem form_scope {n k s l : Nat} (p : Form) (h : p.scoped n k) (σ : Sub)
    (hn : ∀ i, i < n → (σ.num i).scoped s)
    (hs : ∀ i, i < k → σ.set i < l) : (p.sub σ).scoped s l := by
  induction p generalizing n k s l σ with
  | bot => rfl
  | eq a b =>
    obtain ⟨aok,bok⟩ := Conservation.parts h
    exact Conservation.both (term_scope a aok _ hn) (term_scope b bok _ hn)
  | mem a i =>
    obtain ⟨aok,iok⟩ := Conservation.parts h
    exact Conservation.both (term_scope a aok _ hn)
      (decide_eq_true (hs i (of_decide_eq_true iok)))
  | imp _ _ ih ik =>
    exact Conservation.both (ih (Conservation.parts h).1 σ hn hs)
      (ik (Conservation.parts h).2 σ hn hs)
  | allN p ih =>
    refine ih (n := n+1) (k := k) (s := s+1) h σ.liftN ?_ hs
    intro i hi
    cases i with
    | zero => exact decide_eq_true (Nat.zero_lt_succ _)
    | succ i =>
      exact term_scope _ (hn i (Nat.lt_of_succ_lt_succ hi))
        (fun j => .var (j+1)) (fun _ h => decide_eq_true (Nat.succ_lt_succ h))
  | allS p ih =>
    refine ih (n := n) (k := k+1) (l := l+1) h σ.liftS hn ?_
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (hs i (Nat.lt_of_succ_lt_succ hi))

def sentence (m : Theory) (p : Form) (d : Proof) := atTerms (codeM m) (codeF p) (codeD d)

theorem sentence_closed (m : Theory) (p : Form) (d : Proof) : (sentence m p d).scoped 0 0 := by
  refine form_scope checker well_scoped
    { num := push (codeD d) (push (codeF p) (push (codeM m) Term.var)) } ?_ (fun _ h => h)
  intro i hi
  cases i with
  | zero => exact (repD emptyEnv d).closed
  | succ i =>
    cases i with
    | zero => exact (repF emptyEnv p).closed
    | succ i =>
      cases i with
      | zero => exact (repM emptyEnv m).closed
      | succ i => exact False.elim (Nat.not_lt_zero i
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))

theorem sentence_iff (ρ : Env) (m : Theory) (p : Form) (d : Proof) :
    Holds ρ (sentence m p d) ↔ accept m p d = true := by
  have eq := application ρ (codeM m) (codeF p) (codeD d)
  rw [(repM ρ m).eval, (repF ρ p).eval, (repD ρ d).eval] at eq
  exact eq.trans (agreement ρ m p d)

private def subst (σ : Nat → Term) : Sub := { num := σ }

private def provable (Γ : List Form) : Rel Term :=
  fun i x => Derives .aca0 Γ (.mem (Analysis.pair (index i) x) 0)

private theorem atom_sub (a : Atom) (σ : Nat → Term) :
    a.form.sub (subst σ) = .mem (Analysis.pair (index a.symbol) (a.key.eval σ)) 0 :=
  congrArg (fun x => Form.mem x 0) (Code.sub σ (.pair (.lit a.symbol) a.key))

private theorem bind_sub (p : Form) (σ : Nat → Term) (t : Term) :
    ((p.sub (subst σ).liftN).atN t) = p.sub (subst (push t σ)) := by
  apply (Conservation.formComp p (subst σ).liftN (Conservation.inst t)).trans
  apply Conservation.formExt
  refine ⟨?_,fun _ => rfl⟩
  intro i
  cases i with
  | zero => rfl
  | succ i => exact Conservation.upDrop (σ i) t

private theorem clause_derives {Γ : List Form} (c : Clause) (σ : Nat → Term)
    (h : Derives .aca0 Γ (c.form.sub (subst σ))) : c.sat (provable Γ) σ := by
  induction c generalizing σ with
  | head a =>
    change Derives .aca0 Γ (a.form.sub (subst σ)) at h
    rw [atom_sub] at h
    exact h
  | need a c ih =>
    intro u
    apply ih σ
    apply Derives.app (a := a.form.sub (subst σ)) rfl h
    rw [atom_sub]
    exact u
  | bind p ih =>
    intro t
    apply ih (push t σ)
    rw [← bind_sub]
    exact Derives.specN t rfl h

private def Available (b : Program) (σ : Nat → Term) (Γ : List Form) : Prop :=
  ∀ c, Includes c b → c.form.sub (subst σ) ∈ Γ

private theorem model_of_available (b : Program) (σ : Nat → Term) (Γ : List Form)
    (h : Available b σ Γ) : b.sat (provable Γ) σ := by
  induction b with
  | rule c => exact clause_derives c σ (.hyp (h c .here))
  | join l r il ir =>
    exact ⟨il (fun c i => h c (.left i)),ir (fun c i => h c (.right i))⟩

private theorem introduce (b : Program) (σ : Nat → Term) (Γ : List Form) (q : Form)
    (k : ∀ Δ, (∀ x, x ∈ Γ → x ∈ Δ) → Available b σ Δ →
      Derives .aca0 Δ (q.sub (subst σ))) :
    Derives .aca0 Γ ((b.assumeAll q).sub (subst σ)) := by
  induction b generalizing Γ q with
  | rule c =>
    refine Derives.intro rfl (k _ (fun _ h => .tail _ h) ?_)
    intro x i
    cases i
    exact .head _
  | join l r il ir =>
    apply il Γ (r.assumeAll q)
    intro Δ incl hl
    apply ir Δ q
    intro Θ ext hr
    apply k Θ (fun x h => ext x (incl x h))
    intro c i
    cases i with
    | left i => exact ext _ (hl c i)
    | right i => exact hr c i

private theorem query_derives (b : Program) (σ : Nat → Term) (q : Atom)
    (h : ∀ R, b.sat R σ → q.sat R σ) :
    Derives .aca0 [] ((b.query q).sub (subst σ)) := by
  apply Derives.genS rfl
  have e : (b.assumeAll q.form).sub (subst σ).liftS =
      (b.assumeAll q.form).sub (subst σ) := by
    apply Conservation.formExt
    exact ⟨fun _ => rfl,by intro i; cases i <;> rfl⟩
  rw [e]
  apply introduce b σ _ q.form
  intro Γ _ hs
  rw [atom_sub]
  exact h _ (model_of_available b σ Γ hs)

/-- Each individual successful check has an ordinary, closed ACA₀ proof.
    Conversely, proving that specific statement cannot certify a bad input. -/
theorem internal (m : Theory) (p : Form) (d : Proof) :
    (∃ w, accept .aca0 (sentence m p d) w = true) ↔ accept m p d = true := by
  constructor
  · rintro ⟨w,h⟩
    exact (sentence_iff emptyEnv m p d).mp (accept_sound h emptyEnv)
  · intro ok
    apply accept_iff.mpr
    refine ⟨sentence_closed m p d,rfl,?_⟩
    exact query_derives program (push (codeD d) (push (codeF p) (push (codeM m) Term.var)))
      question (fun _ h => (closed_view h).complete m p d ok)

end Peanis.Self

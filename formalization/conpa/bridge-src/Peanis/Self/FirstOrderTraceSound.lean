import Peanis.Self.FirstOrderTrace
namespace Peanis.Self.FirstOrderTrace
set_option genInjectivity false

private theorem getMem {x : Clause} (l : List Clause) (i : Nat)
    (h : ruleAt l i = some x) : x ∈ l := by
  induction l generalizing i with
  | nil => cases i <;> cases h
  | cons a l ih =>
    cases i with
    | zero =>
      change some a = some x at h
      cases h
      exact .head _
    | succ i => exact .tail _ (ih i h)

private theorem memSplit {α : Type} {x : α} (l r : List α)
    (h : x ∈ l ++ r) : x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => exact .inr h
  | cons a l ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ h =>
      cases ih h with
      | inl e => exact .inl (.tail _ e)
      | inr e => exact .inr e

theorem clauses_includes {p : Program} {c : Clause} (h : c ∈ clauses p) : Includes c p := by
  induction p with
  | rule r =>
    change c ∈ [r] at h
    cases h with
    | head => exact .here
    | tail _ h => cases h
  | join l r il ir =>
    change c ∈ clauses l ++ clauses r at h
    rcases memSplit (clauses l) (clauses r) h with h | h
    · exact .left (il h)
    · exact .right (ir h)

theorem rowCheck_sound (R : Rel Nat) (a b i : Nat)
    (hp : program.sat R seedNat)
    (prior : ∀ j, j<i → R (cell a b j 1) (cell a b j 2))
    (h : rowCheck a b i = true) :
    R (cell a b i 1) (cell a b i 2) := by
  unfold rowCheck at h
  split at h
  · contradiction
  · rename_i c e
    have hc : Includes c program := clauses_includes (getMem ruleList (cell a b i 0) e)
    exact clauseCheck_sound R a b i prior c seedNat 0 0 (hc.sat R seedNat hp) h

theorem rowsCheck_sound (R : Rel Nat) (a b k : Nat)
    (hp : program.sat R seedNat) (h : rowsCheck a b k = true) :
    ∀ i, i < k+1 → R (cell a b i 1) (cell a b i 2) := by
  induction k with
  | zero =>
    intro i hi
    have ie : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact rowCheck_sound R a b 0 hp
      (fun j hj => False.elim (Nat.not_lt_zero j hj)) h
  | succ k ih =>
    have hh := andTrue h
    have earlier := ih hh.1
    intro i hi
    cases Nat.lt_succ_iff_lt_or_eq.mp hi with
    | inl lt => exact earlier i lt
    | inr eq =>
      subst i
      exact rowCheck_sound R a b (k+1) hp earlier hh.2

theorem traceCheck_runs {m p d a b k : Nat} (h : traceCheck m p d a b k = true) :
    Runs program seedNat question.symbol (question.key.eval (inputNat m p d)) := by
  have h1 := andTrue h
  have h2 := andTrue h1.2
  have hr := rowsCheck_sound (Runs program seedNat) a b k
    (runs_closed program seedNat) h1.1 k (Nat.lt_succ_self k)
  rw [of_decide_eq_true h2.1,of_decide_eq_true h2.2] at hr
  exact hr

/-- No accepting arithmetic table is allowed to witness junk syntax or a bad proof. -/
theorem traceCheck_noJunk {m p d a b k : Nat} (h : traceCheck m p d a b k = true) :
    ∃ (u : Theory) (q : Form) (e : Proof),
      m = codeM u ∧ p = codeF q ∧ d = codeD e ∧ accept u q e = true := by
  have hr := traceCheck_runs h
  exact no_junk seedNat m p d hr

theorem typedTrace_accept {m : Theory} {p : Form} {d : Proof} {a b k : Nat}
    (h : traceCheck (codeM m) (codeF p) (codeD d) a b k = true) :
    accept m p d = true := by
  obtain ⟨u,q,e,hm,hp,hd,ok⟩ := traceCheck_noJunk h
  have mEq := codeM_inj hm
  have pEq := codeF_inj hp
  have dEq := codeD_inj hd
  subst u; subst q; subst e
  exact ok

/-- EXTERNAL Lean theorem about finite arithmetic witnesses, NOT a
    derivation of the candidate consistency sentence in PA. -/
theorem noFalseTrace (d a b k : Nat) :
    traceCheck (codeM (A:=Nat) .pa) (codeF (A:=Nat) .bot) d a b k ≠ true := by
  intro h
  obtain ⟨u,q,e,hm,hp,_,ok⟩ := traceCheck_noJunk h
  have mEq := codeM_inj hm
  have pEq := codeF_inj hp
  subst u; subst q
  exact rejectsFalse .pa e ok
end Peanis.Self.FirstOrderTrace
#print axioms Peanis.Self.FirstOrderTrace.clauseCheck_sound
#print axioms Peanis.Self.FirstOrderTrace.clauses_includes
#print axioms Peanis.Self.FirstOrderTrace.rowCheck_sound
#print axioms Peanis.Self.FirstOrderTrace.rowsCheck_sound
#print axioms Peanis.Self.FirstOrderTrace.traceCheck_runs
#print axioms Peanis.Self.FirstOrderTrace.traceCheck_noJunk
#print axioms Peanis.Self.FirstOrderTrace.typedTrace_accept
#print axioms Peanis.Self.FirstOrderTrace.noFalseTrace

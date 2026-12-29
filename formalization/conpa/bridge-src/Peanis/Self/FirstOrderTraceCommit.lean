import Peanis.Self.FirstOrderTracePending

namespace Peanis.Self.FirstOrderTrace.Flatten

open SemanticBase

theorem ruleAt_append_left {c : Clause} (l r : List Clause) (n : Nat)
    (h : ruleAt l n=some c) : ruleAt (l++r) n=some c := by
  induction l generalizing n with
  | nil => cases n <;> contradiction
  | cons d ds ih =>
    cases n with
    | zero => exact h
    | succ n => exact ih n h

theorem ruleAt_append_right (l r : List Clause) (n : Nat) :
    ruleAt (l++r) (l.length+n)=ruleAt r n := by
  induction l with
  | nil => change ruleAt r (0+n)=ruleAt r n; rw [Nat.zero_add]
  | cons d ds ih =>
    change ruleAt (d::(ds++r)) (ds.length+1+n)=ruleAt r n
    rw [Nat.add_assoc,Nat.add_comm 1,←Nat.add_assoc]
    exact ih

theorem includes_lookup {p : Program} {c : Clause} (h : Includes c p) :
    ∃j, ruleAt (clauses p) j=some c := by
  induction h with
  | here => exact ⟨0,rfl⟩
  | @left l r h ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j,ruleAt_append_left (clauses l) (clauses r) j hj⟩
  | @right r l h ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨(clauses l).length+j,(ruleAt_append_right (clauses l) (clauses r) j).trans hj⟩

def headRow (rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) : Nat→Nat :=
  fun col => if col=0 then rid else if col=1 then a.symbol else if col=2 then a.key.eval σ
    else if col<3+bindWidth then vs (col-3) else ps (col-(3+bindWidth))

theorem headRow_rule (rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) :
    headRow rid a σ vs ps 0=rid := rfl

theorem headRow_tag (rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) :
    headRow rid a σ vs ps 1=a.symbol := rfl

theorem headRow_key (rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) :
    headRow rid a σ vs ps 2=a.key.eval σ := rfl

theorem headerNe (i col : Nat) (hi : i<3) (hc : 3≤col) : col≠i :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hc)

theorem headRow_bind (rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) (j : Nat) (hj : j<bindWidth) :
    headRow rid a σ vs ps (bindColumn j)=vs j := by
  have h3 : 3≤bindColumn j := Nat.le_add_right _ _
  unfold headRow
  rw [if_neg (headerNe 0 _ (by decide) h3),if_neg (headerNe 1 _ (by decide) h3),
      if_neg (headerNe 2 _ (by decide) h3)]
  change (if 3+j<3+bindWidth then vs (3+j-3) else _) = _
  rw [if_pos (Nat.add_lt_add_left hj 3),undo]

theorem headRow_prem (rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) (j : Nat) :
    headRow rid a σ vs ps (premColumn j)=ps j := by
  have h3 : 3≤premColumn j := Nat.le_trans (Nat.le_add_right 3 bindWidth) (Nat.le_add_right _ j)
  unfold headRow
  rw [if_neg (headerNe 0 _ (by decide) h3),if_neg (headerNe 1 _ (by decide) h3),
      if_neg (headerNe 2 _ (by decide) h3)]
  change (if 3+bindWidth+j<3+bindWidth then _ else ps (3+bindWidth+j-(3+bindWidth))) = _
  rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),undo]

theorem headCommit {r : Reader} {k rid : Nat} {orig : Clause} {a : Atom} {σ : Nat→Nat}
    {nb np : Nat} {vs ps : Nat→Nat}
    (valid : ValidPrefix r k) (h : Pending r k rid orig (.head a) σ nb np vs ps) :
    ValidPrefix (writeRow r k (headRow rid a σ vs ps)) (k+1) := by
  let s := writeRow r k (headRow rid a σ vs ps)
  have shape := rule_shape h.lookup
  have bc : nb=bindings orig := h.bindCount
  have pc : np=premises orig := h.premCount
  have hb : ∀ j, j<nb → s k (bindColumn j)=vs j := by
    intro j hj
    exact (writeRow_here _ _ _ _).trans (headRow_bind _ _ _ _ _ _ (Nat.lt_of_lt_of_le hj ((bc.symm) ▸ shape.1)))
  have hp : ∀ j, j<np → s k (premColumn j)=ps j := by
    intro j hj
    exact (writeRow_here _ _ _ _).trans (headRow_prem _ _ _ _ _ _)
  have hc := h.continuation s k (Nat.le_refl _) (appendAgree _ _ _) hb hp
  have hrow : rowBy s k=true := by
    unfold rowBy
    have eq : s k 0=rid := (writeRow_here _ _ _ _).trans (headRow_rule _ _ _ _ _)
    rw [eq,h.lookup]
    change clauseBy s k seedNat 0 0 orig=true
    rw [hc]
    change (decide (s k 1=a.symbol) && decide (s k 2=a.key.eval σ)) = true
    rw [decide_eq_true ((writeRow_here _ _ _ _).trans (headRow_tag _ _ _ _ _)),
        decide_eq_true ((writeRow_here _ _ _ _).trans (headRow_key _ _ _ _ _))]
    rfl
  exact validPrefix_write valid hrow

theorem commitTag (r : Reader) (k rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) :
    writeRow r k (headRow rid a σ vs ps) k 1=a.symbol :=
  (writeRow_here _ _ _ _).trans (headRow_tag _ _ _ _ _)

theorem commitKey (r : Reader) (k rid : Nat) (a : Atom) (σ vs ps : Nat→Nat) :
    writeRow r k (headRow rid a σ vs ps) k 2=a.key.eval σ :=
  (writeRow_here _ _ _ _).trans (headRow_key _ _ _ _ _)

end Peanis.Self.FirstOrderTrace.Flatten

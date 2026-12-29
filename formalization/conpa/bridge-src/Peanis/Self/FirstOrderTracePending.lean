import Peanis.Self.FirstOrderTraceReaderPack

namespace Peanis.Self.FirstOrderTrace.Flatten

def AgreeBelow (r s : Reader) (k : Nat) : Prop :=
  ∀ i col, i<k → r i col=s i col

theorem agreeBelowRefl (r : Reader) (k : Nat) : AgreeBelow r r k := fun _ _ _=>rfl

theorem agreeBelowTrans {r s t : Reader} {k n : Nat} (h : AgreeBelow r s k)
    (g : AgreeBelow s t n) (hk : k≤n) : AgreeBelow r t k :=
  fun i col hi => (h i col hi).trans (g i col (Nat.lt_of_lt_of_le hi hk))

theorem appendAgree (r : Reader) (k : Nat) (row : Nat→Nat) : AgreeBelow r (writeRow r k row) k :=
  fun i col hi => writeRow_before r k row hi i col (Nat.le_refl _)

def put (f : Nat→Nat) (i v : Nat) : Nat→Nat := fun j=>if j=i then v else f j

theorem putHere (f : Nat→Nat) (i v : Nat) : put f i v i=v := if_pos rfl

theorem putBefore (f : Nat→Nat) (i v j : Nat) (h : j<i) : put f i v j=f j :=
  if_neg (Nat.ne_of_lt h)

/-- A consumed clause is a continuation at any future row q of a valid prefix.
    All previously chosen binder and premise values are explicitly specified;
    earlier referenced rows cannot change. -/
structure Pending (r : Reader) (k rid : Nat) (orig c : Clause) (σ : Nat→Nat)
    (nb np : Nat) (vs ps : Nat→Nat) : Prop where
  lookup : ruleAt ruleList rid=some orig
  bindCount : nb+bindings c=bindings orig
  premCount : np+premises c=premises orig
  continuation :
    ∀ (s : Reader) (q : Nat), k≤q → AgreeBelow r s k →
      (∀ j, j<nb → s q (bindColumn j)=vs j) →
      (∀ j, j<np → s q (premColumn j)=ps j) →
      clauseBy s q seedNat 0 0 orig=clauseBy s q σ nb np c

theorem pendingStart (r : Reader) (k rid : Nat) (orig : Clause)
    (h : ruleAt ruleList rid=some orig) :
    Pending r k rid orig orig seedNat 0 0 seedNat seedNat :=
  ⟨h,Nat.zero_add _,Nat.zero_add _,fun _ _ _ _ _ _=>rfl⟩

theorem pendingExtend {r s : Reader} {k n rid : Nat} {orig c : Clause} {σ : Nat→Nat}
    {nb np : Nat} {vs ps : Nat→Nat} (h : Pending r k rid orig c σ nb np vs ps)
    (kn : k≤n) (ag : AgreeBelow r s k) :
    Pending s n rid orig c σ nb np vs ps := by
  refine ⟨h.lookup,h.bindCount,h.premCount,?_⟩
  intro t q nq st hb hp
  exact h.continuation t q (Nat.le_trans kn nq) (agreeBelowTrans ag st kn) hb hp

theorem pendingBind {r : Reader} {k rid : Nat} {orig c : Clause} {σ : Nat→Nat}
    {nb np : Nat} {vs ps : Nat→Nat}
    (h : Pending r k rid orig (.bind c) σ nb np vs ps) (x : Nat) :
    Pending r k rid orig c (push x σ) (nb+1) np (put vs nb x) ps := by
  have hb : nb+1+bindings c=bindings orig := by
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact h.bindCount
  refine ⟨h.lookup,hb,h.premCount,?_⟩
  intro s q kq ag hv hp
  have prev : ∀ j, j<nb → s q (bindColumn j)=vs j :=
    fun j hj => (hv j (Nat.lt_trans hj (Nat.lt_succ_self _))).trans (putBefore vs nb x j hj)
  have now : s q (bindColumn nb)=x := (hv nb (Nat.lt_succ_self _)).trans (putHere vs nb x)
  rw [h.continuation s q kq ag prev hp]
  change clauseBy s q (push (s q (bindColumn nb)) σ) (nb+1) np c = _
  rw [now]

theorem pendingNeed {r : Reader} {k rid : Nat} {orig c : Clause} {a : Atom} {σ : Nat→Nat}
    {nb np : Nat} {vs ps : Nat→Nat}
    (h : Pending r k rid orig (.need a c) σ nb np vs ps) (j : Nat) (hj : j<k)
    (hs : r j 1=a.symbol) (hv : r j 2=a.key.eval σ) :
    Pending r k rid orig c σ nb (np+1) vs (put ps np j) := by
  have hp : np+1+premises c=premises orig := by
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact h.premCount
  refine ⟨h.lookup,h.bindCount,hp,?_⟩
  intro s q kq ag hb hr
  have prev : ∀ i, i<np → s q (premColumn i)=ps i :=
    fun i hi => (hr i (Nat.lt_trans hi (Nat.lt_succ_self _))).trans (putBefore ps np j i hi)
  have now : s q (premColumn np)=j := (hr np (Nat.lt_succ_self _)).trans (putHere ps np j)
  rw [h.continuation s q kq ag hb prev]
  change (decide (s q (premColumn np)<q) &&
    (decide (s (s q (premColumn np)) 1=a.symbol) &&
      (decide (s (s q (premColumn np)) 2=a.key.eval σ) && clauseBy s q σ nb (np+1) c))) = _
  rw [now,decide_eq_true (Nat.lt_of_lt_of_le hj kq),
    decide_eq_true ((ag j 1 hj).symm.trans hs),decide_eq_true ((ag j 2 hj).symm.trans hv)]
  rfl

end Peanis.Self.FirstOrderTrace.Flatten

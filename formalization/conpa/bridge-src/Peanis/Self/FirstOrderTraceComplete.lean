import Peanis.Self.FirstOrderTraceCommit

namespace Peanis.Self.FirstOrderTrace.Flatten

/-- Every specialization from the actual finite program can be produced after
    an arbitrary already valid prefix, retaining that prefix unchanged. -/
theorem stepsPending {c : Clause} {σ : Nat→Nat} (h : Steps program seedNat c σ) :
    ∀ (r : Reader) (k : Nat), ValidPrefix r k →
      ∃ (s : Reader) (n rid : Nat) (orig : Clause) (nb np : Nat) (vs ps : Nat→Nat),
        k≤n ∧ AgreeBelow r s k ∧ ValidPrefix s n ∧ Pending s n rid orig c σ nb np vs ps := by
  induction h with
  | @start c hc =>
    intro r k valid
    obtain ⟨rid,hr⟩ := includes_lookup hc
    exact ⟨r,k,rid,c,0,0,seedNat,seedNat,Nat.le_refl _,agreeBelowRefl _ _,valid,pendingStart _ _ _ _ hr⟩
  | specialize x h ih =>
    intro r k valid
    obtain ⟨s,n,rid,orig,nb,np,vs,ps,hkn,ag,ok,pending⟩ := ih r k valid
    exact ⟨s,n,rid,orig,nb+1,np,put vs nb x,ps,hkn,ag,ok,pendingBind pending x⟩
  | @discharge a c σ b τ hleft hright eqtag eqkey ihleft ihright =>
    intro r k valid
    obtain ⟨s,n,rid,orig,nb,np,vs,ps,hkn,ag,ok,pending⟩ := ihleft r k valid
    obtain ⟨t,l,rid2,orig2,mb,mp,ws,qs,hnl,ag2,ok2,pending2⟩ := ihright s n ok
    let u := writeRow t l (headRow rid2 b τ ws qs)
    have oku : ValidPrefix u (l+1) := headCommit ok2 pending2
    have ag3 : AgreeBelow t u l := appendAgree _ _ _
    have agu : AgreeBelow s u n := agreeBelowTrans ag2 ag3 hnl
    have hnu : n≤l+1 := Nat.le_trans hnl (Nat.le_succ _)
    have pu := pendingExtend pending hnu agu
    have tag : u l 1=a.symbol := (commitTag t l rid2 b τ ws qs).trans eqtag.symm
    have key : u l 2=a.key.eval σ := (commitKey t l rid2 b τ ws qs).trans eqkey.symm
    exact ⟨u,l+1,rid,orig,nb,np+1,vs,put ps np l,Nat.le_trans hkn hnu,
      agreeBelowTrans ag agu hkn,oku,pendingNeed pu l (Nat.lt_succ_self _) tag key⟩

/-- Close the final head starting from the empty prefix. The returned index
    is the last row, not the number of rows, as required by traceCheck. -/
theorem stepsReader {a : Atom} {σ : Nat→Nat} (h : Steps program seedNat (.head a) σ) :
    ∃ (r : Reader) (k : Nat), ValidPrefix r (k+1) ∧ r k 1=a.symbol ∧ r k 2=a.key.eval σ := by
  let empty : Reader := fun _ _=>0
  have valid : ValidPrefix empty 0 := fun i hi=>False.elim (Nat.not_lt_zero _ hi)
  obtain ⟨s,n,rid,orig,nb,np,vs,ps,_,_,ok,pending⟩ := stepsPending h empty 0 valid
  exact ⟨writeRow s n (headRow rid a σ vs ps),n,headCommit ok pending,
    commitTag _ _ _ _ _ _ _,commitKey _ _ _ _ _ _ _⟩

theorem runs_hasTrace {m p d : Nat}
    (h : Runs program seedNat question.symbol (question.key.eval (inputNat m p d))) :
    HasTrace m p d := by
  obtain ⟨a,σ,hs,etag,ekey⟩ := h
  obtain ⟨r,k,valid,tag,key⟩ := stepsReader hs
  exact witnessFromReader valid (tag.trans etag.symm) (key.trans ekey.symm)

theorem trace_runs_iff (m p d : Nat) :
    HasTrace m p d ↔ Runs program seedNat question.symbol (question.key.eval (inputNat m p d)) := by
  constructor
  · rintro ⟨a,b,k,h⟩
    exact traceCheck_runs h
  · exact runs_hasTrace

theorem accept_hasTrace {m : Theory} {p : Form} {d : Proof} (h : accept m p d=true) :
    HasTrace (codeM m) (codeF p) (codeD d) := by
  apply runs_hasTrace
  exact (accept_runs (A:=Nat) seedNat m p d).mpr h

theorem typed_trace_iff (m : Theory) (p : Form) (d : Proof) :
    HasTrace (codeM m) (codeF p) (codeD d) ↔ accept m p d=true := by
  constructor
  · rintro ⟨a,b,k,h⟩
    exact typedTrace_accept h
  · exact accept_hasTrace

/-- Full correctness, including arbitrary raw natural syntax codes. -/
theorem trace_iff_accepted_codes (m p d : Nat) :
    HasTrace m p d ↔ ∃ (u : Theory) (q : Form) (e : Proof),
      m=codeM u ∧ p=codeF q ∧ d=codeD e ∧ accept u q e=true := by
  constructor
  · rintro ⟨a,b,k,h⟩
    exact traceCheck_noJunk h
  · rintro ⟨u,q,e,rfl,rfl,rfl,h⟩
    exact accept_hasTrace h

/-- Exact standard-model interpretation of the negatively encoded existential
    first-order proof predicate. The double negation is explicit, and is
    eliminable on typed inputs because acceptance is decidable. -/
theorem proofPredicate_nn {ρ n m p d M P D}
    (hm : SemanticBase.Good ρ n m M) (hp : SemanticBase.Good ρ n p P)
    (hd : SemanticBase.Good ρ n d D) :
    Holds ρ (Formula.proofPredicate m p d n) ↔ ¬¬ HasTrace M P D := by
  constructor
  · intro h reject
    apply h
    intro A hA
    apply hA
    intro B hB
    apply hB
    intro K hK
    have ha := ((SemanticBase.fresh_good ρ n A).under B).under K
    have hb := (SemanticBase.fresh_good (ρ.withN A) (n+1) B).under K
    have hk := SemanticBase.fresh_good ((ρ.withN A).withN B) (n+1+1) K
    exact reject ⟨A,B,K,(Semantic.traceFormula_correct (((hm.under A).under B).under K)
      (((hp.under A).under B).under K) (((hd.under A).under B).under K) ha hb hk).mp hK⟩
  · intro h reject
    apply h
    rintro ⟨A,B,K,ok⟩
    apply reject A
    intro rejectB
    apply rejectB B
    intro rejectK
    apply rejectK K
    have ha := ((SemanticBase.fresh_good ρ n A).under B).under K
    have hb := (SemanticBase.fresh_good (ρ.withN A) (n+1) B).under K
    have hk := SemanticBase.fresh_good ((ρ.withN A).withN B) (n+1+1) K
    exact (Semantic.traceFormula_correct (((hm.under A).under B).under K)
      (((hp.under A).under B).under K) (((hd.under A).under B).under K) ha hb hk).mpr ok

/-- On literal typed proof codes, the first-order numeric formula agrees
    exactly with the actual executable accept result in the standard model. -/
theorem proofPredicate_typed (ρ : Env) (n : Nat) (m : Theory) (p : Form) (d : Proof) :
    Holds ρ (Formula.proofPredicate (Formula.lit (codeM m)) (Formula.lit (codeF p))
      (Formula.lit (codeD d)) n) ↔ accept m p d=true := by
  have h := proofPredicate_nn (SemanticBase.goodLit ρ n (codeM m))
    (SemanticBase.goodLit ρ n (codeF p)) (SemanticBase.goodLit ρ n (codeD d))
  constructor
  · intro hv
    by_cases ok : accept m p d=true
    · exact ok
    · exact False.elim (h.mp hv (fun q=>ok ((typed_trace_iff m p d).mp q)))
  · intro ok
    exact h.mpr (fun reject=>reject (accept_hasTrace ok))

end Peanis.Self.FirstOrderTrace.Flatten

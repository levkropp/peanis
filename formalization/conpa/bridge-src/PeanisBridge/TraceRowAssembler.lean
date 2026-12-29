import PeanisBridge.TraceRowPreserve

namespace PeanisBridge.TraceRowAssembler
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open Peanis.Self.FirstOrderTrace
open Peanis.Self (Clause Atom)
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Local data of a new Horn row. The rule is a fixed standard template;
    all binding values, premise row references, and row K are arbitrary model
    numbers. Earlier cells are read from the actual prior beta table. -/
def localClause (a b K : V) (g : V→V) (σ : Nat→V) (bi pi : Nat) : Clause→Prop
  | .head h => g 1 = (h.symbol:V) ∧ g 2 = codeModel σ h.key
  | .bind c => localClause a b K g (Peanis.push (g (bindColumn bi : V)) σ) (bi+1) pi c
  | .need h c =>
    let j := g (premColumn pi : V)
    j<K ∧ betaRead a b (j*(rowWidth:V)+1)=h.symbol ∧
      betaRead a b (j*(rowWidth:V)+2)=codeModel σ h.key ∧ localClause a b K g σ bi (pi+1) c

theorem newCell {a' b' K : V} {g : V→V} (hn : ∀ col : Nat, col<rowWidth → betaRead a' b' (K*(rowWidth:V)+(col:V))=g (col:V))
    (col : Nat) (hc : col<rowWidth) : cellRel a' b' K col (g (col:V)) :=
  (betaRead_graph _ _ _ _).mpr (hn col hc)

theorem clauseAppend {a b a' b' K : V} {g : V→V} (hp : RowAgree a b a' b' K)
    (hn : ∀ col : Nat, col<rowWidth → betaRead a' b' (K*(rowWidth:V)+(col:V))=g (col:V))
    (σ : Nat→V) (bi pi : Nat) (c : Clause) (hbi : bi+bindings c≤bindWidth) (hpi : pi+premises c≤premWidth)
    (h : localClause a b K g σ bi pi c) : clauseRel a' b' K σ bi pi c := by
  induction c generalizing σ bi pi with
  | head x =>
    obtain ⟨hs,hv⟩:=h
    have h1 : 1<rowWidth := by rw [programRowWidth]; decide
    have h2 : 2<rowWidth := by rw [programRowWidth]; decide
    exact ⟨g 1,by simpa using newCell hn 1 h1,g 2,by simpa using newCell hn 2 h2,hs,hv⟩
  | bind c ih =>
    simp only [bindings,premises] at hbi hpi
    have hc : bindColumn bi<rowWidth := by unfold bindColumn rowWidth; omega
    exact ⟨g (bindColumn bi : V),newCell hn _ hc,ih _ (bi+1) pi (by omega) hpi h⟩
  | need x c ih =>
    simp only [bindings,premises] at hbi hpi
    let j:=g (premColumn pi : V)
    obtain ⟨hlt,hs,hv,ht⟩:=h
    have hc : premColumn pi<rowWidth := by unfold premColumn rowWidth; omega
    have h1 : 1<rowWidth := by rw [programRowWidth]; decide
    have h2 : 2<rowWidth := by rw [programRowWidth]; decide
    refine ⟨j,newCell hn _ hc,hlt,?_,ih _ bi (pi+1) hbi (by omega) ht⟩
    refine ⟨(x.symbol:V),?_,codeModel σ x.key,?_,rfl,rfl⟩
    · apply (betaRead_graph _ _ _ _).mpr
      rw [←hp j hlt 1 h1]; simpa [j] using hs
    · apply (betaRead_graph _ _ _ _).mpr
      rw [←hp j hlt 2 h2]; simpa [j] using hv

theorem choicesSelect {a b row r : V} (k idx : Nat) (cs : List Clause) (c : Clause)
    (h : ruleAt cs idx=some c) (htag : r=(k+idx:Nat))
    (hc : clauseRel a b row (fun _=>0) 0 0 c) : choicesRel a b row r k cs := by
  induction cs generalizing k idx with
  | nil => simp [ruleAt] at h
  | cons x cs ih =>
    cases idx with
    | zero =>
      simp [ruleAt] at h
      subst x
      exact .inl ⟨by simpa using htag,hc⟩
    | succ idx =>
      apply Or.inr
      apply ih (k+1) idx (by simpa [ruleAt] using h) _
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 idx] using htag

theorem ruleAt_mem {cs : List Clause} {idx : Nat} {c : Clause} (h : ruleAt cs idx=some c) : c∈cs := by
  induction cs generalizing idx with
  | nil => simp [ruleAt] at h
  | cons x cs ih =>
    cases idx with
    | zero => simp [ruleAt] at h; subst x; exact List.mem_cons_self
    | succ idx => exact List.mem_cons_of_mem _ (ih (by simpa [ruleAt] using h))

/-- Actual uniform row constructor: any of the 127 literal Peanis Horn
    templates can be appended to an arbitrary model-coded valid trace by
    specifying the finitely many row cells and satisfying the local checks.
    All earlier rows are retained. -/
theorem appendCheckedRow (a b K : V) (g : V→V) (hg : 𝚺ᴬ₁-Function₁ g)
    (hprev : ∀ row<K,rowRel a b row) (idx : Nat) (c : Clause) (hidx : ruleAt ruleList idx=some c)
    (htag : g 0=(idx:V)) (hlocal : localClause a b K g (fun _=>0) 0 0 c) :
    ∃ a' b', (∀ row<K+1,rowRel a' b' row) ∧ RowAgree a b a' b' K ∧
       ∀ col : Nat, col<rowWidth → betaRead a' b' (K*(rowWidth:V)+(col:V))=g (col:V) := by
  obtain ⟨a',b',hp,hn⟩:=repackRow a b K g hg
  have h0 : 0<rowWidth := by rw [programRowWidth]; decide
  have hw := ruleWidths c (ruleAt_mem hidx)
  have hc := clauseAppend hp hn (fun _=>0) 0 0 c (by simpa using hw.1) (by simpa using hw.2) hlocal
  have hrow : rowRel a' b' K := by
    refine ⟨g 0,newCell hn 0 h0,?_⟩
    exact choicesSelect 0 idx ruleList c hidx (by simpa using htag) hc
  refine ⟨a',b',?_,hp,hn⟩
  intro j hj
  by_cases e : j=K
  · subst j; exact hrow
  · exact (prefixPreserve hp).mp hprev j (lt_of_le_of_ne (le_iff_lt_succ.mpr hj) e)

end PeanisBridge.TraceRowAssembler

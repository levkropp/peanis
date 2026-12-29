import PeanisBridge.TraceModelRepack

namespace PeanisBridge.TraceRowPreserve
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation
open Peanis.Self.FirstOrderTrace
open Peanis.Self (Clause Atom)
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def RowAgree (a b a' b' K : V) : Prop :=
  ∀ row < K, ∀ col : Nat, col<rowWidth →
    betaRead a b (row*(rowWidth:V)+(col:V)) = betaRead a' b' (row*(rowWidth:V)+(col:V))

theorem cellPreserve {a b a' b' K row : V} (h : RowAgree a b a' b' K) (hr : row<K)
    (col : Nat) (hc : col<rowWidth) (v : V) : cellRel a b row col v ↔ cellRel a' b' row col v := by
  unfold cellRel
  rw [betaRead_graph,betaRead_graph,h row hr col hc]

theorem atomPreserve {a b a' b' K row : V} (h : RowAgree a b a' b' K) (hr : row<K)
    (σ : Nat→V) (g : Atom) : atomRel a b row σ g ↔ atomRel a' b' row σ g := by
  unfold atomRel
  have h1 : 1<rowWidth := by rw [programRowWidth]; decide
  have h2 : 2<rowWidth := by rw [programRowWidth]; decide
  simp only [cellPreserve h hr 1 h1,cellPreserve h hr 2 h2]

theorem clausePreserve {a b a' b' K row : V} (h : RowAgree a b a' b' K) (hr : row<K)
    (σ : Nat→V) (bi pi : Nat) (c : Clause) (hb : bi+bindings c≤bindWidth) (hp : pi+premises c≤premWidth) :
    clauseRel a b row σ bi pi c ↔ clauseRel a' b' row σ bi pi c := by
  induction c generalizing row σ bi pi with
  | head g => exact atomPreserve h hr σ g
  | bind c ih =>
    simp only [bindings,premises] at hb hp
    have hc : bindColumn bi<rowWidth := by unfold bindColumn rowWidth; omega
    rw [clauseRel,clauseRel]
    apply exists_congr; intro v
    exact and_congr (cellPreserve h hr _ hc v) (ih hr (Peanis.push v σ) (bi+1) pi (by omega) hp)
  | need g c ih =>
    simp only [bindings,premises] at hb hp
    have hc : premColumn pi<rowWidth := by unfold premColumn rowWidth; omega
    rw [clauseRel,clauseRel]
    apply exists_congr; intro j
    rw [cellPreserve h hr _ hc j]
    constructor
    · rintro ⟨hj,hlt,hat,hcl⟩
      exact ⟨hj,hlt,(atomPreserve h (lt_trans hlt hr) σ g).mp hat,(ih hr σ bi (pi+1) hb (by omega)).mp hcl⟩
    · rintro ⟨hj,hlt,hat,hcl⟩
      exact ⟨hj,hlt,(atomPreserve h (lt_trans hlt hr) σ g).mpr hat,(ih hr σ bi (pi+1) hb (by omega)).mpr hcl⟩

theorem ruleWidths : ∀ c∈ruleList, bindings c≤bindWidth ∧ premises c≤premWidth := by
  have h : ruleList.all (fun c => decide (bindings c≤bindWidth ∧ premises c≤premWidth)) = true := by decide +kernel
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

theorem choicesPreserve {a b a' b' K row : V} (h : RowAgree a b a' b' K) (hr : row<K)
    (r : V) (k : Nat) (cs : List Clause) (hs : ∀ c∈cs,bindings c≤bindWidth ∧ premises c≤premWidth) :
    choicesRel a b row r k cs ↔ choicesRel a' b' row r k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hw := hs c (List.mem_cons_self)
    rw [choicesRel,choicesRel,clausePreserve h hr _ 0 0 c (by simpa using hw.1) (by simpa using hw.2)]
    rw [ih (k+1) (fun c hc=>hs c (List.mem_cons_of_mem _ hc))]

theorem rowPreserve {a b a' b' K row : V} (h : RowAgree a b a' b' K) (hr : row<K) :
    rowRel a b row ↔ rowRel a' b' row := by
  unfold rowRel
  have h0 : 0<rowWidth := by rw [programRowWidth]; decide
  apply exists_congr; intro r
  exact and_congr (cellPreserve h hr 0 h0 r) (choicesPreserve h hr r 0 ruleList ruleWidths)

/-- Packing a longer table preserves all earlier checked rows, including
    nonstandard prefixes. Earlier premise references remain valid by their
    explicit strict bound, not by meta-level finite list induction. -/
theorem prefixPreserve {a b a' b' K : V} (h : RowAgree a b a' b' K) :
    (∀ row<K, rowRel a b row) ↔ ∀ row<K, rowRel a' b' row := by
  constructor
  · intro p row hr; exact (rowPreserve h hr).mp (p row hr)
  · intro p row hr; exact (rowPreserve h hr).mpr (p row hr)


theorem rowIndex_lt {r K : V} (hr : r<K) {col : Nat} (hc : col<rowWidth) :
    r*(rowWidth:V)+(col:V) < K*(rowWidth:V) := by
  have hcol : (col:V)<(rowWidth:V) := Nat.cast_lt.mpr hc
  have h1 : r*(rowWidth:V)+(col:V) < r*(rowWidth:V)+(rowWidth:V) := by simpa [add_comm] using add_lt_add_left hcol (r*(rowWidth:V))
  have h2 : r*(rowWidth:V)+(rowWidth:V) ≤ K*(rowWidth:V) := by
    calc
      r*(rowWidth:V)+(rowWidth:V) = (r+1)*(rowWidth:V) := by simp [add_mul]
      _ ≤ K*(rowWidth:V) := Arithmetic.mul_le_mul_right (a:=(rowWidth:V)) (succ_le_iff_lt.mpr hr)
  exact lt_of_lt_of_le h1 h2

/-- Repack one entire native rule row, preserving the prior arbitrary model
    prefix. The new row is represented by any definable cell assignment. -/
theorem repackRow (a b K : V) (g : V→V) (hg : 𝚺ᴬ₁-Function₁ g) :
    ∃ a' b', RowAgree a b a' b' K ∧ ∀ col : Nat, col<rowWidth → betaRead a' b' (K*(rowWidth:V)+(col:V))=g (col:V) := by
  obtain ⟨a',b',hp,hn⟩:=repackExtend a b (K*(rowWidth:V)) (rowWidth:V) g hg
  refine ⟨a',b',?_,?_⟩
  · intro row hr col hc
    exact (hp _ (rowIndex_lt hr hc)).symm
  · intro col hc; exact hn _ (Nat.cast_lt.mpr hc)

/-- Repacking a row and constructing the actual wf_zeroN Horn rule yields
    an extended valid trace prefix in every IΣ₁ model. -/
theorem appendZeroN (a b K : V) (hprev : ∀ row<K, rowRel a b row) :
    ∃ a' b', (∀ row<K+1, rowRel a' b' row) ∧ cellRel a' b' K 1 0 ∧ cellRel a' b' K 2 0 := by
  obtain ⟨a',b',hp,hn⟩:=repackRow a b K (fun _=>0) (by definability)
  have hc (col : Nat) (hcol : col<rowWidth) : cellRel a' b' K col 0 :=
    (betaRead_graph _ _ _ _).mpr (hn col hcol)
  have h0 : 0<rowWidth := by rw [programRowWidth]; decide
  have h1 : 1<rowWidth := by rw [programRowWidth]; decide
  have h2 : 2<rowWidth := by rw [programRowWidth]; decide
  have hhead : ruleList = (.head (Peanis.Self.Symbolic.r_isN Peanis.Self.Symbolic.p_zeroN)) :: ruleList.tail := by rfl
  have hrow : rowRel a' b' K := by
    refine ⟨0,hc 0 h0,?_⟩
    rw [hhead,choicesRel]
    left
    refine ⟨rfl,?_⟩
    change atomRel a' b' K (fun _=>0) (Peanis.Self.Symbolic.r_isN Peanis.Self.Symbolic.p_zeroN)
    exact ⟨0,hc 1 h1,0,hc 2 h2,rfl,rfl⟩
  refine ⟨a',b',?_,hc 1 h1,hc 2 h2⟩
  intro row hr
  by_cases e : row=K
  · subst row; exact hrow
  · have hlt := lt_of_le_of_ne (le_iff_lt_succ.mpr hr) e
    exact (prefixPreserve hp).mp hprev row hlt

end PeanisBridge.TraceRowPreserve

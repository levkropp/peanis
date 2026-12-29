import PeanisBridge.TraceRowAssembler

namespace PeanisBridge.TracePrefixConcat
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open Peanis.Self.FirstOrderTrace
open Peanis.Self (Clause Atom)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- When concatenating two independent valid prefixes, shift every premise
    reference in the second prefix by the number of rows in the first.
    Head, tag and binding cells retain exactly their old values. -/
def ShiftedRows (a b a' b' K L : V) : Prop :=
  ∀ row<L, ∀ col : Nat, col<rowWidth →
    betaRead a' b' ((K+row)*(rowWidth:V)+(col:V)) =
      if col < premColumn 0 then betaRead a b (row*(rowWidth:V)+(col:V))
      else K+betaRead a b (row*(rowWidth:V)+(col:V))

theorem shiftedOrdinary {a b a' b' K L row : V} (h : ShiftedRows a b a' b' K L)
    (hr : row<L) (col : Nat) (hc : col<rowWidth) (ordinary : col<premColumn 0) (v : V) :
    cellRel a b row col v ↔ cellRel a' b' (K+row) col v := by
  unfold cellRel
  rw [betaRead_graph,betaRead_graph,h row hr col hc,if_pos ordinary]

theorem shiftedPremise {a b a' b' K L row : V} (h : ShiftedRows a b a' b' K L)
    (hr : row<L) (pi : Nat) (hp : pi<premWidth) {j : V}
    (old : cellRel a b row (premColumn pi) j) :
    cellRel a' b' (K+row) (premColumn pi) (K+j) := by
  unfold cellRel at *
  have hc : premColumn pi<rowWidth := by unfold premColumn rowWidth; omega
  have hnot : ¬ premColumn pi < premColumn 0 := by unfold premColumn; omega
  rw [betaRead_graph] at *
  rw [h row hr (premColumn pi) hc,if_neg hnot,old]

theorem shiftedAtom {a b a' b' K L row : V} (h : ShiftedRows a b a' b' K L) (hr : row<L)
    (σ : Nat→V) (g : Atom) : atomRel a b row σ g ↔ atomRel a' b' (K+row) σ g := by
  unfold atomRel
  have h1 : 1<rowWidth := by rw [programRowWidth]; decide
  have h2 : 2<rowWidth := by rw [programRowWidth]; decide
  have p1 : 1<premColumn 0 := by unfold premColumn; omega
  have p2 : 2<premColumn 0 := by unfold premColumn; omega
  simp only [shiftedOrdinary h hr 1 h1 p1,shiftedOrdinary h hr 2 h2 p2]

theorem shiftedClause {a b a' b' K L row : V} (h : ShiftedRows a b a' b' K L) (hr : row<L)
    (σ : Nat→V) (bi pi : Nat) (c : Clause) (hb : bi+bindings c≤bindWidth)
    (hp : pi+premises c≤premWidth) :
    clauseRel a b row σ bi pi c → clauseRel a' b' (K+row) σ bi pi c := by
  induction c generalizing σ bi pi with
  | head g => exact (shiftedAtom h hr σ g).mp
  | bind c ih =>
    simp only [bindings,premises] at hb hp
    have hc : bindColumn bi<rowWidth := by unfold bindColumn rowWidth; omega
    have ordinary : bindColumn bi<premColumn 0 := by unfold bindColumn premColumn; omega
    rintro ⟨v,hv,ht⟩
    exact ⟨v,(shiftedOrdinary h hr _ hc ordinary v).mp hv,ih _ (bi+1) pi (by omega) hp ht⟩
  | need g c ih =>
    simp only [bindings,premises] at hb hp
    rintro ⟨j,hj,hlt,hat,hcl⟩
    refine ⟨K+j,shiftedPremise h hr pi (by omega) hj,?_,?_,ih _ bi (pi+1) hb (by omega) hcl⟩
    · simpa [add_comm] using add_lt_add_left hlt K
    · exact (shiftedAtom h (lt_trans hlt hr) σ g).mp hat

theorem shiftedChoices {a b a' b' K L row : V} (h : ShiftedRows a b a' b' K L) (hr : row<L)
    (r : V) (k : Nat) (cs : List Clause) (hs : ∀ c∈cs,bindings c≤bindWidth ∧ premises c≤premWidth) :
    choicesRel a b row r k cs → choicesRel a' b' (K+row) r k cs := by
  induction cs generalizing k with
  | nil => intro h; exact h
  | cons c cs ih =>
    have hw := hs c (List.mem_cons_self)
    rintro (⟨htag,hc⟩|rest)
    · exact .inl ⟨htag,shiftedClause h hr _ 0 0 c (by simpa using hw.1) (by simpa using hw.2) hc⟩
    · exact .inr (ih (k+1) (fun c hc=>hs c (List.mem_cons_of_mem _ hc)) rest)

theorem shiftedRow {a b a' b' K L row : V} (h : ShiftedRows a b a' b' K L) (hr : row<L) :
    rowRel a b row → rowRel a' b' (K+row) := by
  rintro ⟨r,hc,ht⟩
  have hw : 0<rowWidth := by rw [programRowWidth]; decide
  have hp : 0<premColumn 0 := by unfold premColumn; omega
  exact ⟨r,(shiftedOrdinary h hr 0 hw hp r).mp hc,shiftedChoices h hr r 0 ruleList ruleWidths ht⟩

/-- The actual old proof tables may have arbitrary model-coded lengths. No
    meta-level traversal of nonstandard rows occurs in the concatenator. -/
noncomputable def shiftCells (a b K : V) (i : V) : V :=
  if i % (rowWidth:V) < (premColumn 0:V) then betaRead a b i else K+betaRead a b i

instance shiftCells_definable (a b K : V) : 𝚺ᴬ₁-Function₁ (shiftCells a b K) := by
  change 𝚺ᴬ₁.Definable (fun v : Fin 2→V => v 0=shiftCells a b K (v 1))
  apply Bounding.HierarchySymbol.Definable.of_iff (Q:=fun v : Fin 2→V =>
    (v 1 % (rowWidth:V) < (premColumn 0:V) ∧ v 0=betaRead a b (v 1)) ∨
    ((premColumn 0:V) ≤ v 1 % (rowWidth:V) ∧ v 0=K+betaRead a b (v 1)))
  · definability
  · intro v; by_cases h : v 1 % (rowWidth:V) < (premColumn 0:V)
    · simp [shiftCells,h,not_le_of_gt h]
    · simp [shiftCells,h,le_of_not_gt h]

theorem repackConcat (a b c d K L : V) :
    ∃ a' b', RowAgree a b a' b' K ∧ ShiftedRows c d a' b' K L := by
  obtain ⟨a',b',hp,hn⟩ := repackExtend a b (K*(rowWidth:V)) (L*(rowWidth:V))
    (shiftCells c d K) (shiftCells_definable c d K)
  refine ⟨a',b',?_,?_⟩
  · intro row hr col hc
    exact (hp _ (rowIndex_lt hr hc)).symm
  · intro row hr col hc
    have h := hn _ (rowIndex_lt hr hc)
    have hi : (K+row)*(rowWidth:V)+(col:V) = K*(rowWidth:V)+(row*(rowWidth:V)+(col:V)) := by rw [add_mul,add_assoc]
    rw [hi,h]
    have modEq : (row*(rowWidth:V)+(col:V)) % (rowWidth:V) = col := Arithmetic.mod_mul_add_of_lt row (rowWidth:V) (Nat.cast_lt.mpr hc)
    rw [shiftCells,modEq]
    by_cases q : col<premColumn 0
    · simp [q,show (col:V)<(premColumn 0:V) from Nat.cast_lt.mpr q]
    · simp [q,show ¬(col:V)<(premColumn 0:V) from fun h=>q (Nat.cast_lt.mp h)]

theorem prefixConcat (a b c d K L : V) (h₁ : ∀ row<K,rowRel a b row)
    (h₂ : ∀ row<L,rowRel c d row) :
    ∃ a' b', (∀ row<K+L,rowRel a' b' row) ∧ RowAgree a b a' b' K ∧ ShiftedRows c d a' b' K L := by
  obtain ⟨a',b',hleft,hright⟩ := repackConcat a b c d K L
  refine ⟨a',b',?_,hleft,hright⟩
  intro row hr
  by_cases hl : row<K
  · exact (prefixPreserve hleft).mp h₁ row hl
  · have hk : K≤row := le_of_not_gt hl
    have he : K+(row-K)=row := by rw [add_comm,tsub_add_cancel_of_le hk]
    have hs : row-K<L := by
      apply lt_of_add_lt_add_left (a:=K)
      rw [he]; exact hr
    rw [←he]
    exact shiftedRow hright hs (h₂ _ hs)

end PeanisBridge.TracePrefixConcat

import PeanisBridge.TraceFormulaSyntax

namespace PeanisBridge.TraceSharedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TracePrefixConcat PeanisBridge.TraceHasAtom
open Peanis.Self.FirstOrderTrace
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def AtomAt (a b K j sym value : V) : Prop :=
  j<K ∧ betaRead a b (j*(rowWidth:V)+1)=sym ∧ betaRead a b (j*(rowWidth:V)+2)=value

theorem prefixLeftAtom {a b K L a' b' j sym value : V}
    (hl : RowAgree a b a' b' K)
    (h : AtomAt a b K j sym value) : AtomAt a' b' (K+L) j sym value := by
  rcases h with ⟨hj,hs,hv⟩
  have hw1 : 1<rowWidth := by rw [programRowWidth]; decide
  have hw2 : 2<rowWidth := by rw [programRowWidth]; decide
  refine ⟨lt_of_lt_of_le hj le_self_add,?_,?_⟩
  · have hh := hl j hj 1 hw1
    simpa using hh.symm.trans (by simpa using hs)
  · have hh := hl j hj 2 hw2
    simpa using hh.symm.trans (by simpa using hv)

theorem prefixRightAtom {c d K L a' b' j sym value : V}
    (hr : ShiftedRows c d a' b' K L)
    (h : AtomAt c d L j sym value) : AtomAt a' b' (K+L) (K+j) sym value := by
  rcases h with ⟨hj,hs,hv⟩
  have hw1 : 1<rowWidth := by rw [programRowWidth]; decide
  have hw2 : 2<rowWidth := by rw [programRowWidth]; decide
  have ho1 : 1<premColumn 0 := by unfold premColumn; omega
  have ho2 : 2<premColumn 0 := by unfold premColumn; omega
  refine ⟨by simpa [add_comm] using add_lt_add_left hj K,?_,?_⟩
  · have hh := hr j hj 1 hw1
    rw [ite_eq_left ho1] at hh
    simpa using hh.trans (by simpa using hs)
  · have hh := hr j hj 2 hw2
    rw [ite_eq_left ho2] at hh
    simpa using hh.trans (by simpa using hv)

/-- Assemble the numeric traces for the finitely many premises of one fixed
    Horn clause. The outer list is only the fixed template's finite premise
    list; the lengths and contents of each actual trace are arbitrary V. -/
theorem sharedPrefix (atoms : List (V×V))
    (h : ∀ atom ∈ atoms, HasAtom atom.1 atom.2) :
    ∃ a b K : V, (∀ row<K,rowRel a b row) ∧
      ∀ atom ∈ atoms, ∃ j, AtomAt a b K j atom.1 atom.2 := by
  induction atoms with
  | nil =>
    refine ⟨0,0,0,?_,?_⟩
    · intro row hr; exact False.elim (not_lt_zero hr)
    · simp
  | cons atom rest ih =>
    obtain ⟨a,b,K,j,hj,hp,hs,hv⟩ := h atom (by simp)
    obtain ⟨c,d,L,hq,hrest⟩ := ih (fun z hz=>h z (by simp [hz]))
    obtain ⟨a',b',hp',hl,hr⟩ := prefixConcat a b c d K L hp hq
    refine ⟨a',b',K+L,hp',?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨j,prefixLeftAtom hl ⟨hj,hs,hv⟩⟩
    · obtain ⟨k,hk⟩ := hrest z hz
      exact ⟨K+k,prefixRightAtom hr hk⟩
end PeanisBridge.TraceSharedPrefix

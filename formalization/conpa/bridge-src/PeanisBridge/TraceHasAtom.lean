import PeanisBridge.TracePrefixConcat

namespace PeanisBridge.TraceHasAtom
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TracePrefixConcat
open PeanisBridge.TraceBoundedGenerator PeanisBridge.TraceBoundedAgreement
open PeanisBridge Peanis.Self.FirstOrderModel
open Peanis.Self.FirstOrderTrace Peanis.Self.FirstOrderTrace.Formula
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def rowSlot (i : Nat) : T := fun n=>.var (n-3+i)
theorem rowSlotStable (i : Nat) : StableAt 3 (rowSlot i) := by
  intro j hj
  change Peanis.Term.var (j+1-3+i) = Peanis.Term.var ((j-3+i)+1)
  congr 1; omega

def rowBoundedOpen : 𝚺ᴬ₀.Semisentence 3 := bRow (rowSlot 0) (rowSlot 1) (rowSlot 2) 3

theorem rowBoundedOpen_eval (e : Fin 3→V) :
    rowBoundedOpen.val.Evalb e ↔ rowRel (e 0) (e 1) (e 2) := by
  unfold rowBoundedOpen
  rw [agRow (rowSlotStable 0) (rowSlotStable 1) (rowSlotStable 2) e]
  have h := trRow (rowSlotStable 0) (rowSlotStable 1) (rowSlotStable 2) (envOf e)
  rw [h]
  rfl

instance rowRelDefined : 𝚺ᴬ₀-Relation₃ (rowRel : V→V→V→Prop) via rowBoundedOpen :=
  .mk fun e=>rowBoundedOpen_eval e

instance rowRelDefinable : 𝚺ᴬ₀-Relation₃ (rowRel : V→V→V→Prop) := rowRelDefined.to_definable

/-- A model-numeric atom occurs in some valid finite Horn prefix. The
    particular preceding row is a numerical witness, not a host list. -/
def HasAtom (sym value : V) : Prop :=
  ∃ a b K j : V, j<K ∧ (∀ row<K, rowRel a b row) ∧
    betaRead a b (j*(rowWidth:V)+1)=sym ∧ betaRead a b (j*(rowWidth:V)+2)=value

instance hasAtomDefinable : 𝚺ᴬ₁-Relation (HasAtom : V→V→Prop) := by
  unfold HasAtom
  definability

noncomputable def succNumCells (n j : V) (i : V) : V :=
  if i=0 then 1 else if i=2 then n+1 else if i=(bindColumn 0:V) then n
  else if i=(premColumn 0:V) then j else 0

instance succNumCellsDefinable (n j : V) : 𝚺ᴬ₁-Function₁ (succNumCells n j) := by
  change 𝚺ᴬ₁.Definable (fun v : Fin 2→V => v 0=succNumCells n j (v 1))
  apply Bounding.HierarchySymbol.Definable.of_iff (Q:=fun v : Fin 2→V =>
    (v 1=0 ∧ v 0=1) ∨
    (v 1≠0 ∧ v 1=2 ∧ v 0=n+1) ∨
    (v 1≠0 ∧ v 1≠2 ∧ v 1=(bindColumn 0:V) ∧ v 0=n) ∨
    (v 1≠0 ∧ v 1≠2 ∧ v 1≠(bindColumn 0:V) ∧ v 1=(premColumn 0:V) ∧ v 0=j) ∨
    (v 1≠0 ∧ v 1≠2 ∧ v 1≠(bindColumn 0:V) ∧ v 1≠(premColumn 0:V) ∧ v 0=0))
  · definability
  · intro v; unfold succNumCells; split_ifs <;> simp_all

theorem hasZeroN : HasAtom (0:V) 0 := by
  have hp : ∀ row<(0:V), rowRel 0 0 row := by intro i hi; exact False.elim (not_lt_zero hi)
  obtain ⟨a,b,h,h1,h2⟩ := appendZeroN 0 0 0 hp
  refine ⟨a,b,1,0,Arithmetic.zero_lt_one,?_,?_,?_⟩
  · simpa using h
  · unfold cellRel at h1
    simpa only [Nat.cast_one] using (betaRead_graph _ _ _ _).mp h1
  · unfold cellRel at h2
    simpa only [Nat.cast_ofNat] using (betaRead_graph _ _ _ _).mp h2

theorem hasSuccN {n : V} (h : HasAtom (0:V) n) : HasAtom (0:V) (n+1) := by
  obtain ⟨a,b,K,j,hj,hprev,h1,h2⟩:=h
  let g := succNumCells n j
  have hidx : ruleAt ruleList 1 = some Peanis.Self.Symbolic.wf_s := by rfl
  have htag : g 0=((1:Nat):V) := by simp [g,succNumCells]
  have hlocal : localClause a b K g (fun _=>0) 0 0 Peanis.Self.Symbolic.wf_s := by
    simp [Peanis.Self.Symbolic.wf_s,Peanis.Self.Symbolic.rule,Peanis.Self.Symbolic.quantify,
      localClause,Peanis.Self.Symbolic.r_isN,Peanis.Self.Symbolic.p_s,
      g,succNumCells,bindColumn,premColumn,programBindWidth,hj,h1,h2]
    constructor <;> rfl
  obtain ⟨a',b',hp,_,hn⟩:=appendCheckedRow a b K g (succNumCellsDefinable n j)
    hprev 1 _ hidx htag hlocal
  refine ⟨a',b',K+1,K,by simp,hp,?_,?_⟩
  · have hh : 1<rowWidth := by rw [programRowWidth]; decide
    simpa [g,succNumCells,bindColumn,premColumn,programBindWidth] using hn 1 hh
  · have hh : 2<rowWidth := by rw [programRowWidth]; decide
    simpa [g,succNumCells] using hn 2 hh

/-- The PA numeral sort is realized for every model number, including
    nonstandard n, via actual internal Sigma-one induction and Horn rows. -/
theorem hasNumTrace (n : V) : HasAtom (0:V) n := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => exact hasZeroN
  | succ n ih => exact hasSuccN ih

end PeanisBridge.TraceHasAtom

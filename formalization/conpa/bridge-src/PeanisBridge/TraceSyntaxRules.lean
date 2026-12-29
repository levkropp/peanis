import PeanisBridge.TraceHasAtom
import PeanisBridge.InverseTermCode

namespace PeanisBridge.TraceSyntaxRules
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TracePrefixConcat PeanisBridge.TraceHasAtom
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
open PeanisBridge.InverseTermCode
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Fixed finite native row layout for the frequently used nullary, unary
    and binary syntax rules. Every field is a model number. -/
noncomputable def syntaxCells (idx sym : Nat) (value x y j k : V) (i : V) : V :=
  if i=0 then idx else if i=1 then sym else if i=2 then value
  else if i=(bindColumn 0:V) then x else if i=(bindColumn 1:V) then y
  else if i=(premColumn 0:V) then j else if i=(premColumn 1:V) then k else 0

instance syntaxCellsDefinable (idx sym : Nat) (value x y j k : V) :
    𝚺ᴬ₁-Function₁ (syntaxCells idx sym value x y j k) := by
  change 𝚺ᴬ₁.Definable (fun v : Fin 2→V => v 0=syntaxCells idx sym value x y j k (v 1))
  apply Bounding.HierarchySymbol.Definable.of_iff (Q:=fun v : Fin 2→V =>
    (v 1=0 ∧ v 0=(idx:V)) ∨
    (v 1≠0 ∧ v 1=1 ∧ v 0=(sym:V)) ∨
    (v 1≠0 ∧ v 1≠1 ∧ v 1=2 ∧ v 0=value) ∨
    (v 1≠0 ∧ v 1≠1 ∧ v 1≠2 ∧ v 1=(bindColumn 0:V) ∧ v 0=x) ∨
    (v 1≠0 ∧ v 1≠1 ∧ v 1≠2 ∧ v 1≠(bindColumn 0:V) ∧ v 1=(bindColumn 1:V) ∧ v 0=y) ∨
    (v 1≠0 ∧ v 1≠1 ∧ v 1≠2 ∧ v 1≠(bindColumn 0:V) ∧ v 1≠(bindColumn 1:V) ∧ v 1=(premColumn 0:V) ∧ v 0=j) ∨
    (v 1≠0 ∧ v 1≠1 ∧ v 1≠2 ∧ v 1≠(bindColumn 0:V) ∧ v 1≠(bindColumn 1:V) ∧ v 1≠(premColumn 0:V) ∧ v 1=(premColumn 1:V) ∧ v 0=k) ∨
    (v 1≠0 ∧ v 1≠1 ∧ v 1≠2 ∧ v 1≠(bindColumn 0:V) ∧ v 1≠(bindColumn 1:V) ∧ v 1≠(premColumn 0:V) ∧ v 1≠(premColumn 1:V) ∧ v 0=0))
  · definability
  · intro v; unfold syntaxCells; split_ifs <;> simp_all

theorem syntaxCells_tag (idx sym : Nat) (value x y j k : V) :
    syntaxCells idx sym value x y j k 0 = (idx:V) := by simp [syntaxCells]

theorem syntaxCells_sym (idx sym : Nat) (value x y j k : V) :
    syntaxCells idx sym value x y j k 1 = (sym:V) := by simp [syntaxCells]

theorem syntaxCells_value (idx sym : Nat) (value x y j k : V) :
    syntaxCells idx sym value x y j k 2 = value := by simp [syntaxCells]

/-- Finish an arbitrary locally checked syntax rule in an actual Horn prefix. -/
theorem syntaxFinish (a b K : V) (hp : ∀ row<K,rowRel a b row)
    (idx sym : Nat) (value x y j k : V) (c : Clause) (hidx : ruleAt ruleList idx = some c)
    (hlocal : localClause a b K (syntaxCells idx sym value x y j k) (fun _=>0) 0 0 c) :
    HasAtom (sym:V) value := by
  obtain ⟨a',b',hp',_,hn⟩:=appendCheckedRow a b K _ (syntaxCellsDefinable idx sym value x y j k)
    hp idx c hidx (syntaxCells_tag idx sym value x y j k) hlocal
  refine ⟨a',b',K+1,K,by simp,hp',?_,?_⟩
  · have hw : 1<rowWidth := by rw [programRowWidth]; decide
    simpa only [syntaxCells_sym,Nat.cast_one] using hn 1 hw
  · have hw : 2<rowWidth := by rw [programRowWidth]; decide
    simpa only [syntaxCells_value,Nat.cast_ofNat] using hn 2 hw

theorem hasNullary (idx sym : Nat) (out : Code)
    (hidx : ruleAt ruleList idx = some (rule 0 [] ⟨sym,out,none⟩)) :
    HasAtom (sym:V) (codeModel (fun _=>0) out) := by
  apply syntaxFinish 0 0 0 (fun row hr=>False.elim (not_lt_zero hr)) idx sym _ 0 0 0 0 _ hidx
  simp [rule,quantify,localClause,syntaxCells,Peanis.Self.Atom.key]

theorem hasUnary (idx input output : Nat) (out : Code) (x : V)
    (h : HasAtom (input:V) x)
    (hidx : ruleAt ruleList idx = some (rule 1 [⟨input,.slot 0,none⟩] ⟨output,out,none⟩)) :
    HasAtom (output:V) (codeModel (Peanis.push x (fun _=>0)) out) := by
  obtain ⟨a,b,K,j,hj,hp,hs,hv⟩:=h
  apply syntaxFinish a b K hp idx output _ x 0 j 0 _ hidx
  simp [rule,quantify,localClause,syntaxCells,bindColumn,premColumn,programBindWidth,
    Peanis.Self.Atom.key,Peanis.push,codeModel,hj,hs,hv]

theorem hasBinary (idx input₁ input₂ output : Nat) (out : Code) (x y : V)
    (h₁ : HasAtom (input₁:V) x) (h₂ : HasAtom (input₂:V) y)
    (hidx : ruleAt ruleList idx = some (rule 2 [⟨input₁,.slot 1,none⟩,⟨input₂,.slot 0,none⟩] ⟨output,out,none⟩)) :
    HasAtom (output:V) (codeModel (Peanis.push y (Peanis.push x (fun _=>0))) out) := by
  obtain ⟨a,b,K,j,hj,hp,hs,hv⟩:=h₁
  obtain ⟨c,d,L,k,hk,hq,ht,hu⟩:=h₂
  obtain ⟨a',b',hp',hl,hr⟩:=prefixConcat a b c d K L hp hq
  have hw1 : 1<rowWidth := by rw [programRowWidth]; decide
  have hw2 : 2<rowWidth := by rw [programRowWidth]; decide
  have ho1 : 1<premColumn 0 := by unfold premColumn; omega
  have ho2 : 2<premColumn 0 := by unfold premColumn; omega
  have hs' : betaRead a' b' (j*(rowWidth:V)+1)=(input₁:V) := by
    have h := hl j hj 1 hw1
    simpa using h.symm.trans (by simpa using hs)
  have hv' : betaRead a' b' (j*(rowWidth:V)+2)=x := by
    have h := hl j hj 2 hw2
    simpa using h.symm.trans (by simpa using hv)
  have ht' : betaRead a' b' ((K+k)*(rowWidth:V)+1)=(input₂:V) := by
    have h := hr k hk 1 hw1
    rw [ite_eq_left ho1] at h
    simpa using h.trans (by simpa using ht)
  have hu' : betaRead a' b' ((K+k)*(rowWidth:V)+2)=y := by
    have h := hr k hk 2 hw2
    rw [ite_eq_left ho2] at h
    simpa using h.trans (by simpa using hu)
  have hj' : j<K+L := lt_of_lt_of_le hj le_self_add
  have hk' : K+k<K+L := by simpa [add_comm] using add_lt_add_left hk K
  apply syntaxFinish a' b' (K+L) hp' idx output _ x y j (K+k) _ hidx
  simp [rule,quantify,localClause,syntaxCells,bindColumn,premColumn,programBindWidth,
    Peanis.Self.Atom.key,Peanis.push,codeModel,hj',hk',hs',hv',ht',hu']

end PeanisBridge.TraceSyntaxRules

import PeanisBridge.TraceSharedPrefix

namespace PeanisBridge.TraceMultiPremise
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceModelRepack PeanisBridge.TraceModelRelation PeanisBridge.TraceRowPreserve
open PeanisBridge.TraceRowAssembler PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceSharedPrefix
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def overlay (f : V→V) (i v : V) (j : V) : V := if j=i then v else f j

theorem overlayDefinable (f : V→V) (hf : 𝚺ᴬ₁-Function₁ f) (i v : V) : 𝚺ᴬ₁-Function₁ (overlay f i v) := by
  change 𝚺ᴬ₁.Definable (fun w : Fin 2→V => w 0=overlay f i v (w 1))
  apply Bounding.HierarchySymbol.Definable.of_iff (Q:=fun w : Fin 2→V =>
    (w 1=i ∧ w 0=v) ∨ (w 1≠i ∧ w 0=f (w 1)))
  · definability
  · intro w; simp [overlay]; split_ifs <;> simp_all

/-- Add two further premise references to the existing two-binder row.
    All cells and row indices are actual model values. -/
noncomputable def cells4 (idx sym : Nat) (value x y j k l m : V) : V→V :=
  overlay (overlay (syntaxCells idx sym value x y j k) (premColumn 2:V) l) (premColumn 3:V) m

theorem cells4Definable (idx sym : Nat) (value x y j k l m : V) : 𝚺ᴬ₁-Function₁ (cells4 idx sym value x y j k l m) :=
  overlayDefinable _ (overlayDefinable _ (syntaxCellsDefinable idx sym value x y j k) _ _) _ _

/-- Finish any locally audited row with a definable cell graph. -/
theorem finishRow (a b K : V) (hp : ∀ row<K,rowRel a b row) (g : V→V) (hg : 𝚺ᴬ₁-Function₁ g)
    (idx sym : Nat) (value : V) (c : Clause) (hidx : ruleAt ruleList idx=some c)
    (h0 : g 0=(idx:V)) (h1 : g 1=(sym:V)) (h2 : g 2=value)
    (hc : localClause a b K g (fun _=>0) 0 0 c) : HasAtom (sym:V) value := by
  obtain ⟨a',b',hp',_,hn⟩:=appendCheckedRow a b K g hg hp idx c hidx h0 hc
  refine ⟨a',b',K+1,K,by simp,hp',?_,?_⟩
  · have hw : 1<rowWidth := by rw [programRowWidth]; decide
    simpa only [Nat.cast_one,h1] using hn 1 hw
  · have hw : 2<rowWidth := by rw [programRowWidth]; decide
    simpa only [Nat.cast_ofNat,h2] using hn 2 hw
theorem hasFour (idx s₁ s₂ s₃ s₄ out : Nat) (p₁ p₂ p₃ p₄ output : Code) (x y : V)
    (h₁ : HasAtom (s₁:V) (codeModel (Peanis.push y (Peanis.push x (fun _=>0))) p₁))
    (h₂ : HasAtom (s₂:V) (codeModel (Peanis.push y (Peanis.push x (fun _=>0))) p₂))
    (h₃ : HasAtom (s₃:V) (codeModel (Peanis.push y (Peanis.push x (fun _=>0))) p₃))
    (h₄ : HasAtom (s₄:V) (codeModel (Peanis.push y (Peanis.push x (fun _=>0))) p₄))
    (hidx : ruleAt ruleList idx = some (rule 2 [⟨s₁,p₁,none⟩,⟨s₂,p₂,none⟩,⟨s₃,p₃,none⟩,⟨s₄,p₄,none⟩] ⟨out,output,none⟩)) :
    HasAtom (out:V) (codeModel (Peanis.push y (Peanis.push x (fun _=>0))) output) := by
  let σ : Nat→V := Peanis.push y (Peanis.push x (fun _=>0))
  let a₁ : V×V := ((s₁:V),codeModel σ p₁)
  let a₂ : V×V := ((s₂:V),codeModel σ p₂)
  let a₃ : V×V := ((s₃:V),codeModel σ p₃)
  let a₄ : V×V := ((s₄:V),codeModel σ p₄)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a₁,a₂,a₃,a₄] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨j,hj,hjS,hjV⟩ := hs a₁ (by simp)
  obtain ⟨k,hk,hkS,hkV⟩ := hs a₂ (by simp)
  obtain ⟨l,hl,hlS,hlV⟩ := hs a₃ (by simp)
  obtain ⟨m,hm,hmS,hmV⟩ := hs a₄ (by simp)
  dsimp [a₁,a₂,a₃,a₄] at hjS hjV hkS hkV hlS hlV hmS hmV
  let g := cells4 idx out (codeModel σ output) x y j k l m
  refine finishRow a b K hp g (cells4Definable _ _ _ _ _ _ _ _ _) idx out _ _ hidx ?_ ?_ ?_ ?_
  · simp [g,cells4,overlay,syntaxCells,premColumn,programBindWidth,σ]
  · simp [g,cells4,overlay,syntaxCells,premColumn,programBindWidth,σ]
  · simp [g,cells4,overlay,syntaxCells,premColumn,programBindWidth,σ]
  · simp [rule,quantify,localClause,g,cells4,overlay,syntaxCells,bindColumn,premColumn,programBindWidth,
      Peanis.Self.Atom.key,σ,hj,hk,hl,hm,hjS,hjV,hkS,hkV,hlS,hlV,hmS,hmV]
theorem hasTwoOneBinder (idx s₁ s₂ out : Nat) (p₁ p₂ output : Code) (x : V)
    (h₁ : HasAtom (s₁:V) (codeModel (Peanis.push x (fun _=>0)) p₁))
    (h₂ : HasAtom (s₂:V) (codeModel (Peanis.push x (fun _=>0)) p₂))
    (hidx : ruleAt ruleList idx = some (rule 1 [⟨s₁,p₁,none⟩,⟨s₂,p₂,none⟩] ⟨out,output,none⟩)) :
    HasAtom (out:V) (codeModel (Peanis.push x (fun _=>0)) output) := by
  let σ : Nat→V := Peanis.push x (fun _=>0)
  let a₁ : V×V := ((s₁:V),codeModel σ p₁)
  let a₂ : V×V := ((s₂:V),codeModel σ p₂)
  obtain ⟨a,b,K,hp,hs⟩ := sharedPrefix [a₁,a₂] (by
    intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl <;> assumption)
  obtain ⟨j,hj,hjS,hjV⟩ := hs a₁ (by simp)
  obtain ⟨k,hk,hkS,hkV⟩ := hs a₂ (by simp)
  dsimp [a₁,a₂] at hjS hjV hkS hkV
  apply syntaxFinish a b K hp idx out _ x 0 j k _ hidx
  simp [rule,quantify,localClause,syntaxCells,bindColumn,premColumn,programBindWidth,
    Peanis.Self.Atom.key,σ,hj,hk,hjS,hjV,hkS,hkV]
end PeanisBridge.TraceMultiPremise

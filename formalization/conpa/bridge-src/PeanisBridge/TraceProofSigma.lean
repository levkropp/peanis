import PeanisBridge.TraceConBounded

namespace PeanisBridge.TraceProofSigma
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge PeanisBridge.TraceBoundedGenerator PeanisBridge.TraceBoundedAgreement
open Peanis.Self.FirstOrderTrace
open Peanis.Self.FirstOrderTrace.Formula
open Peanis.Self.FirstOrderModel
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384

abbrev proofSlot (i : Nat) : T := fun n => .var (n-3+i)

/-- The existential witnesses use the same HOAS binders as the original
    proofPredicate, and the first three slots remain arbitrary codes d,p,m. -/
def proofMatrix : 𝚺ᴬ₀.Semisentence 6 :=
  bTrace (proofSlot 2) (proofSlot 1) (proofSlot 0) (fresh 3) (fresh 4) (fresh 5) 6

def proofMatrixOpen : Peanis.Form :=
  traceFormula (proofSlot 2) (proofSlot 1) (proofSlot 0) (fresh 3) (fresh 4) (fresh 5) 6

def proofOpen : Peanis.Form := proofPredicate (proofSlot 2) (proofSlot 1) (proofSlot 0) 3

def proofSigma : 𝚺ᴬ₁.Semisentence 3 :=
  .exs (.exs (.exs (Bounding.HierarchySymbol.Semiformula.ofZero proofMatrix 𝚺ᴬ₁)))

def provableSigma : 𝚺ᴬ₁.Semisentence 2 := .exs proofSigma

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

theorem proofMatrix_agree (e : Fin 6→V) : proofMatrix.val.Evalb e ↔ truth (modelOps V) (envOf e) proofMatrixOpen := by
  unfold proofMatrix proofMatrixOpen
  exact agTrace (stableFresh 3).next.next (stableFresh 4).next (stableFresh 5) e

theorem proofSigma_eval (e : Fin 3→V) : proofSigma.val.Evalb e ↔ ∃ a b k : V, proofMatrix.val.Evalb (k :> b :> a :> e) := by
  simp [proofSigma]

theorem proofSigma_tau (e : Fin 3→V) : proofSigma.val.Evalb e ↔ (tauForm (fun _=>none) 3 proofOpen).Evalb e := by
  have h := tauForm_eval (modelOps V) 1 (·<·) (fun _=>rfl) (ξ:=Empty) (fun _=>none) e Empty.elim proofOpen
  rw [structure_standard] at h
  change (tauForm (fun _=>none) 3 proofOpen).Evalb e ↔ truth (modelOps V) (envOf e) proofOpen at h
  rw [proofSigma_eval,h]
  change (∃ a b k : V, proofMatrix.val.Evalb (k :> b :> a :> e)) ↔
    tr (envOf e) (proofPredicate (proofSlot 2) (proofSlot 1) (proofSlot 0)) 3
  unfold proofPredicate
  simp only [trSome]
  simp only [proofMatrix_agree,envOf_push]
  rfl

theorem provableSigma_eval (p m : V) : provableSigma.val.Evalb ![p,m] ↔
    ∃ d a b k : V, proofMatrix.val.Evalb ![k,b,a,d,p,m] := by
  change (∃ d : V, proofSigma.val.Evalb ![d,p,m]) ↔ _
  simp only [proofSigma_eval]

end PeanisBridge.TraceProofSigma

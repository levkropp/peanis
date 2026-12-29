import PeanisBridge.TraceBoundedAgreement

namespace PeanisBridge.TraceConBounded
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge PeanisBridge.TraceBoundedGenerator PeanisBridge.TraceBoundedAgreement
open Peanis.Self.FirstOrderTrace
open Peanis.Self.FirstOrderModel
open Peanis.Self (codeM codeF)
open Peanis.Self.FirstOrderTrace.Formula

abbrev conSlot (i : Nat) : T := fun n => .var (n-4+i)
abbrev modePA : T := Peanis.Self.FirstOrderTrace.Formula.lit (codeM (A:=Nat) .pa)
abbrev conclusionBot : T := Peanis.Self.FirstOrderTrace.Formula.lit (codeF (A:=Nat) .bot)

def conMatrix : 𝚺ᴬ₀.Semisentence 4 :=
  bTrace modePA conclusionBot (fresh 0) (fresh 1) (fresh 2) (fresh 3) 4

def conOpen : Peanis.Form :=
  traceFormula modePA conclusionBot (fresh 0) (fresh 1) (fresh 2) (fresh 3) 4

def boundedCon : 𝚷ᴬ₁.Semisentence 0 :=
  .all (.all (.all (.all (Bounding.HierarchySymbol.Semiformula.negSigma
    (Bounding.HierarchySymbol.Semiformula.ofZero conMatrix 𝚺ᴬ₁)))))

theorem conSlotStable (i : Nat) : StableAt 4 (conSlot i) := by
  intro j hj
  change Peanis.Term.var (j+1-4+i) = Peanis.Term.var ((j-4+i)+1)
  apply congrArg Peanis.Term.var
  omega

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

theorem conMatrix_agree (e : Fin 4→V) : conMatrix.val.Evalb e ↔ truth (modelOps V) (envOf e) conOpen := by
  unfold conMatrix conOpen
  exact agTrace (stableFresh 1).next.next (stableFresh 2).next (stableFresh 3) e

theorem env0 : envOf (![] : Fin 0→V) = (fun _ => (0:V)) := by
  funext i; simp [envOf,rhoOf,modelOps]

theorem boundedCon_eval : boundedCon.val.Evalb (![] : Fin 0→V) ↔
    ∀ d a b k : V, ¬conMatrix.val.Evalb ![k,b,a,d] := by
  simp [boundedCon]

/-- Exact original closed Peanis numerical consistency sentence has the
    same truth value as the explicit Pi-one Foundation formula throughout
    the weak-base model class. This is not itself a PA proof of consistency. -/
theorem boundedCon_tau : boundedCon.val.Evalb (![] : Fin 0→V) ↔
    (closedTau conPA).Evalb (![] : Fin 0→V) := by
  have h := closedTau_eval (modelOps V) 1 (·<·) (fun _=>rfl) conPA
  rw [structure_standard] at h
  change (closedTau conPA).Evalb (![] : Fin 0→V) ↔ truth (modelOps V) (fun _=>(0:V)) conPA at h
  rw [boundedCon_eval, h]
  change (∀ d a b k : V, ¬ conMatrix.val.Evalb ![k,b,a,d]) ↔
    (∀ d a b k : V, ¬ truth (modelOps V) (Peanis.push k (Peanis.push b (Peanis.push a (Peanis.push d (fun _=>0))))) conOpen)
  have henv (d a b k : V) : envOf ![k,b,a,d] = Peanis.push k (Peanis.push b (Peanis.push a (Peanis.push d (fun _=>0)))) := by
    rw [envOf_push,envOf_push,envOf_push,envOf_push,env0]
  simp only [conMatrix_agree,henv]


/-- The equivalence is derivable already in the exact Foundation PA-minus
    calculus, by first-order completeness applied to all PA-minus models. -/
theorem boundedCon_equiv_PAminus : 𝗣𝗔⁻ ⊢ (boundedCon.val 🡘 closedTau conPA) := by
  apply Arithmetic.complete 𝗣𝗔⁻ _
  intro M _ _
  simpa using (boundedCon_tau (V:=M))

end PeanisBridge.TraceConBounded

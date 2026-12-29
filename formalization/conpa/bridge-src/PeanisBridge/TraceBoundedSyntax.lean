import PeanisBridge.TraceBounds
import Foundation.FirstOrder.Arithmetic.Definability.Hierarchy

namespace PeanisBridge.TraceBoundedSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceBounds

/-- Typed Delta-zero Foundation formula for an actual Peanis additive
    order witness, retaining the same orientation and parameters. -/
def addBounded : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma “x y. ∃ d < y+1, x+d=y”

/-- Typed Delta-zero formula for the actual beta cell remainder relation. -/
def betaBounded : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “a b i v. v < a+1 ∧ v < 1+(i+1)*b ∧ ∃ q < a+1, a=q*(1+(i+1)*b)+v”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

theorem addBounded_eval (x y : V) : addBounded.val.Evalb ![x,y] ↔ ∃ d, x+d=y := by
  simpa [addBounded] using (addWitnessBound x y).symm

theorem betaBounded_eval (a b i v : V) : betaBounded.val.Evalb ![a,b,i,v] ↔
    v < 1+(i+1)*b ∧ ∃ q, a=q*(1+(i+1)*b)+v := by
  simpa [betaBounded] using (betaBounds a b i v).symm

end PeanisBridge.TraceBoundedSyntax
#print axioms PeanisBridge.TraceBoundedSyntax.addBounded
#print axioms PeanisBridge.TraceBoundedSyntax.betaBounded
#print axioms PeanisBridge.TraceBoundedSyntax.addBounded_eval
#print axioms PeanisBridge.TraceBoundedSyntax.betaBounded_eval

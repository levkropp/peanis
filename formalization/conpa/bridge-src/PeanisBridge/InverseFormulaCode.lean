import PeanisBridge.InverseTermCode
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

namespace PeanisBridge.InverseFormulaCode
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseSyntax
open Arithmetic (eqIndex ltIndex eqIndex_ne_ltIndex)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def eqCode (a b : V) : V := forkV 1 (forkV a b)
def impCode (a b : V) : V := forkV 3 (forkV a b)
def negCode (a : V) : V := impCode a 0
def andCode (a b : V) : V := negCode (impCode a (negCode b))
def orCode (a b : V) : V := impCode (negCode a) b
def allCode (a : V) : V := forkV 4 a
def exCode (a : V) : V := negCode (allCode (negCode a))
-- Here the two operand codes already correspond to lifted terms.
def lessCode (a b : V) : V := exCode (eqCode (forkV 3 (forkV (forkV 2 a) 0)) b)

def forkGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “y a b. y = (a+b)*(a+b)+a”
def eqGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “y a b. ∃ q, !forkGraph q a b ∧ !forkGraph y 1 q”
def impGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “y a b. ∃ q, !forkGraph q a b ∧ !forkGraph y 3 q”
def negGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y a. !impGraph y a 0”
def andGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “y a b. ∃ c, !negGraph c b ∧ ∃ d, !impGraph d a c ∧ !negGraph y d”
def orGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “y a b. ∃ c, !negGraph c a ∧ !impGraph y c b”
def allGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y a. !forkGraph y 4 a”
def exGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y a. ∃ c, !negGraph c a ∧ ∃ d, !allGraph d c ∧ !negGraph y d”
def lessGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y a b. ∃ c, !forkGraph c 2 a ∧ ∃ d, !forkGraph d c 0 ∧ ∃ e, !forkGraph e 3 d ∧
     ∃ f, !eqGraph f e b ∧ !exGraph y f”

instance forkV.defined : 𝚺ᴬ₁-Function₂ (forkV : V→V→V) via forkGraph := .mk fun v => by
  simp [forkGraph,forkV]

instance eqCode.defined : 𝚺ᴬ₁-Function₂ (eqCode : V→V→V) via eqGraph := .mk fun v => by
  simp [eqGraph,eqCode]

instance impCode.defined : 𝚺ᴬ₁-Function₂ (impCode : V→V→V) via impGraph := .mk fun v => by
  simp [impGraph,impCode]

instance negCode.defined : 𝚺ᴬ₁-Function₁ (negCode : V→V) via negGraph := .mk fun v => by
  simp [negGraph,negCode]

instance andCode.defined : 𝚺ᴬ₁-Function₂ (andCode : V→V→V) via andGraph := .mk fun v => by
  simp [andGraph,andCode]

instance orCode.defined : 𝚺ᴬ₁-Function₂ (orCode : V→V→V) via orGraph := .mk fun v => by
  simp [orGraph,orCode]

instance allCode.defined : 𝚺ᴬ₁-Function₁ (allCode : V→V) via allGraph := .mk fun v => by
  simp [allGraph,allCode]

instance exCode.defined : 𝚺ᴬ₁-Function₁ (exCode : V→V) via exGraph := .mk fun v => by
  simp [exGraph,exCode]

instance lessCode.defined : 𝚺ᴬ₁-Function₂ (lessCode : V→V→V) via lessGraph := .mk fun v => by
  simp [lessGraph,lessCode]

noncomputable def relCode (n R v : V) : V :=
  if R = eqIndex then eqCode (sigmaTermCode n v.[0]) (sigmaTermCode n v.[1])
  else if R = ltIndex then lessCode (sigmaTermCode (n+1) (termBShift ℒₒᵣ v.[0]))
    (sigmaTermCode (n+1) (termBShift ℒₒᵣ v.[1]))
  else 0

noncomputable def relGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y n R v.
    (R = ↑eqIndex → ∃ t, !nthDef t v 0 ∧ ∃ u, !nthDef u v 1 ∧
      ∃ a, !sigmaTermCodeGraph a n t ∧ ∃ b, !sigmaTermCodeGraph b n u ∧ !eqGraph y a b) ∧
    (R = ↑ltIndex → ∃ t, !nthDef t v 0 ∧ ∃ u, !nthDef u v 1 ∧
      ∃ t', !(termBShiftGraph ℒₒᵣ) t' t ∧ ∃ u', !(termBShiftGraph ℒₒᵣ) u' u ∧
      ∃ a, !sigmaTermCodeGraph a (n+1) t' ∧ ∃ b, !sigmaTermCodeGraph b (n+1) u' ∧ !lessGraph y a b) ∧
    (R ≠ ↑eqIndex → R ≠ ↑ltIndex → y = 0)”

instance relCode.defined : 𝚺ᴬ₁-Function₃ (relCode : V→V→V→V) via relGraph := .mk fun v => by
  simp only [relCode,relGraph]
  split_ifs <;> simp_all [eqIndex_ne_ltIndex,eqIndex_ne_ltIndex.symm]

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := relGraph.rew (Rew.subst ![#0,#1,#3,#4])
  nrel := .mkSigma “y n k R v. ∃ p, !relGraph p n R v ∧ !negGraph y p”
  verum := .mkSigma “y n. !impGraph y 0 0”
  falsum := .mkSigma “y n. y = 0”
  and := .mkSigma “y n p q a b. !andGraph y a b”
  or := .mkSigma “y n p q a b. !orGraph y a b”
  all := .mkSigma “y n p ys. ∃ a, !nthDef a ys 0 ∧ !allGraph y a”
  exs := .mkSigma “y n p ys. ∃ a, !nthDef a ys 0 ∧ !exGraph y a”
  allChanges := .mkSigma “n' n i. n' = n+1”
  exsChanges := .mkSigma “n' n i. n' = n+1”

private theorem relField : 𝚺ᴬ₁-Function₄ (fun n (_:V) R v => relCode n R v) via blueprint.rel := .mk fun v => by
  simpa [blueprint,Matrix.comp_vecCons',Matrix.constant_eq_singleton] using relCode.defined.defined ![v 0,v 1,v 3,v 4]

private theorem nrelField : 𝚺ᴬ₁-Function₄ (fun n (_:V) R v => negCode (relCode n R v)) via blueprint.nrel := .mk fun v => by
  simp [blueprint]

private theorem verumField : 𝚺ᴬ₁-Function₁ (fun (_:V) => impCode (0:V) 0) via blueprint.verum := .mk fun v => by
  simp [blueprint]

private theorem falsumField : 𝚺ᴬ₁-Function₁ (fun (_:V) => (0:V)) via blueprint.falsum := .mk fun v => by
  simp [blueprint]

private theorem andField : 𝚺ᴬ₁-Function₅ (fun (_ _ _:V) a b => andCode a b) via blueprint.and := .mk fun v => by
  simp [blueprint]

private theorem orField : 𝚺ᴬ₁-Function₅ (fun (_ _ _:V) a b => orCode a b) via blueprint.or := .mk fun v => by
  simp [blueprint]

private theorem allField : 𝚺ᴬ₁-Function₃ (fun (_ _:V) ys => allCode ys.[0]) via blueprint.all := .mk fun v => by
  simp [blueprint]

private theorem exsField : 𝚺ᴬ₁-Function₃ (fun (_ _:V) ys => exCode ys.[0]) via blueprint.exs := .mk fun v => by
  simp [blueprint]

private theorem allChangesField : 𝚺ᴬ₁-Function₂ (fun n (_:V) => n+1) via blueprint.allChanges := .mk fun v => by
  simp [blueprint]

private theorem exChangesField : 𝚺ᴬ₁-Function₂ (fun n (_:V) => n+1) via blueprint.exsChanges := .mk fun v => by
  simp [blueprint]

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel n _ R v := relCode n R v
  nrel n _ R v := negCode (relCode n R v)
  verum _ := impCode 0 0
  falsum _ := 0
  and _ _ _ a b := andCode a b
  or _ _ _ a b := orCode a b
  all _ _ ys := allCode ys.[0]
  exs _ _ ys := exCode ys.[0]
  allChanges n _ := n+1
  exsChanges n _ := n+1
  rel_defined := relField
  nrel_defined := nrelField
  verum_defined := verumField
  falsum_defined := falsumField
  and_defined := andField
  or_defined := orField
  all_defined := allField
  exs_defined := exsField
  allChanges_defined := allChangesField
  exChanges_defined := exChangesField
  allChanges_monotone := fun _ => le_rfl
  exsChanges_monotone := fun _ => le_rfl

noncomputable def sigmaFormulaCode (n p : V) : V := construction.result ℒₒᵣ n p

noncomputable def sigmaFormulaCodeGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint.result ℒₒᵣ

instance sigmaFormulaCode.defined : 𝚺ᴬ₁-Function₂ (sigmaFormulaCode : V→V→V) via sigmaFormulaCodeGraph :=
  .mk fun v => construction.result_defined.defined v

instance sigmaFormulaCode.definable : 𝚫ᴬ₁-Function₂ (sigmaFormulaCode : V→V→V) :=
  sigmaFormulaCode.defined.graph_delta.to_definable

@[simp] theorem sigmaFormulaCode_rel (n : V) {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    sigmaFormulaCode n (^rel k R v) = relCode n R v := by simp [sigmaFormulaCode,hR,hv,construction]

@[simp] theorem sigmaFormulaCode_nrel (n : V) {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v) :
    sigmaFormulaCode n (^nrel k R v) = negCode (relCode n R v) := by simp [sigmaFormulaCode,hR,hv,construction]

@[simp] theorem sigmaFormulaCode_verum (n : V) : sigmaFormulaCode n (^⊤ : V) = impCode 0 0 := by
  simp [sigmaFormulaCode,construction]

@[simp] theorem sigmaFormulaCode_falsum (n : V) : sigmaFormulaCode n (^⊥ : V) = 0 := by
  simp [sigmaFormulaCode,construction]

@[simp] theorem sigmaFormulaCode_and (n : V) {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    sigmaFormulaCode n (p ^⋏ q) = andCode (sigmaFormulaCode n p) (sigmaFormulaCode n q) := by
  simp [sigmaFormulaCode,construction,hp,hq]

@[simp] theorem sigmaFormulaCode_or (n : V) {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    sigmaFormulaCode n (p ^⋎ q) = orCode (sigmaFormulaCode n p) (sigmaFormulaCode n q) := by
  simp [sigmaFormulaCode,construction,hp,hq]

@[simp] theorem sigmaFormulaCode_all (n : V) {p : V} (hp : IsUFormula ℒₒᵣ p) :
    sigmaFormulaCode n (^∀ p) = allCode (sigmaFormulaCode (n+1) p) := by
  simp [sigmaFormulaCode,construction,hp]

@[simp] theorem sigmaFormulaCode_ex (n : V) {p : V} (hp : IsUFormula ℒₒᵣ p) :
    sigmaFormulaCode n (^∃ p) = exCode (sigmaFormulaCode (n+1) p) := by
  simp [sigmaFormulaCode,construction,hp]

end PeanisBridge.InverseFormulaCode

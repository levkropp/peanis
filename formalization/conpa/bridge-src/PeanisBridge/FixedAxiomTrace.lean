import PeanisBridge.TraceModelRelation
import Peanis.Self.FirstOrderTraceComplete
import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness
import Foundation.FirstOrder.Incompleteness.Definability

namespace PeanisBridge.FixedAxiomTrace
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge PeanisBridge.TraceProofSigma PeanisBridge.TraceBoundedAgreement PeanisBridge.TraceModelRelation
open Peanis.Self.FirstOrderTrace Peanis.Self.FirstOrderTrace.Formula
open Peanis.Self.FirstOrderModel
open Peanis.Self.FirstOrderTrace.SemanticBase
open Peanis.Self (codeM codeF codeD)
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

/-- Standard-natural exact compatibility of the previous negative semantics
    and the arbitrary-model first-order truth recursion on FO formulas. -/
theorem natTerm (ρ : Peanis.Env) (t : Peanis.Term) : termVal (modelOps Nat) ρ.num t=t.eval ρ := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih
  | add t u it iu =>
    change termVal (modelOps Nat) ρ.num t + termVal (modelOps Nat) ρ.num u = t.eval ρ + u.eval ρ
    rw [it,iu]
  | mul t u it iu =>
    change termVal (modelOps Nat) ρ.num t * termVal (modelOps Nat) ρ.num u = t.eval ρ * u.eval ρ
    rw [it,iu]

theorem natTruth (ρ : Peanis.Env) (p : Peanis.Form) (fo : p.firstOrder=true) :
    truth (modelOps Nat) ρ.num p ↔ Peanis.Holds ρ p := by
  induction p generalizing ρ with
  | bot => rfl
  | eq t u =>
    change (termVal (modelOps Nat) ρ.num t=termVal (modelOps Nat) ρ.num u) ↔ _
    rw [natTerm,natTerm]; rfl
  | mem t i => contradiction
  | allS p ih => contradiction
  | imp p q ip iq =>
    have hpq := Bool.and_eq_true_iff.mp fo
    exact imp_congr (ip ρ hpq.1) (iq ρ hpq.2)
  | allN p ih => exact forall_congr' fun x=>ih (ρ.withN x) fo

theorem goodOpenSlot (ρ : Peanis.Env) (i : Nat) : Good ρ 6 (fun n=>Peanis.Term.var (n-6+i)) (ρ.num i) := by
  intro xs
  change (extend ρ xs).num (6+xs.length-6+i) = ρ.num i
  rw [show 6+xs.length-6+i=xs.length+i by omega,extend_old]

theorem traceOpen_nat_check (m p d a b k : Nat) :
    PeanisBridge.TraceBoundedGenerator.bTraceOpen.val.Evalb ![k,b,a,d,p,m] ↔ traceCheck m p d a b k=true := by
  let ρ : Peanis.Env := ⟨envOf (![k,b,a,d,p,m] : Fin 6→Nat),fun _ _=>False⟩
  rw [traceOpen_agree,natTruth ρ traceOpen traceOpen_firstOrder]
  have e := Peanis.Self.FirstOrderTrace.Semantic.traceFormula_correct
    (goodOpenSlot ρ 5) (goodOpenSlot ρ 4) (goodOpenSlot ρ 3)
    (goodOpenSlot ρ 2) (goodOpenSlot ρ 1) (goodOpenSlot ρ 0)
  change Peanis.Holds ρ traceOpen ↔ traceCheck m p d a b k=true at e
  exact e

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

theorem traceOpen_native (m p d a b k : V) :
    PeanisBridge.TraceBoundedGenerator.bTraceOpen.val.Evalb ![k,b,a,d,p,m] ↔ traceRel m p d a b k := by
  rw [traceOpen_agree]
  have h := trTrace (stableOpenSlot 5) (stableOpenSlot 4) (stableOpenSlot 3) (stableOpenSlot 2) (stableOpenSlot 1) (stableOpenSlot 0)
    (envOf (![k,b,a,d,p,m] : Fin 6→V))
  change truth (modelOps V) (envOf (![k,b,a,d,p,m] : Fin 6→V)) traceOpen ↔ traceRel m p d a b k at h
  exact h

/-- Every actual accepted standard concrete Peanis proof has its exact
    arithmetic trace in every PA-minus model by bounded absoluteness. This
    is only the standard-code adapter, not arbitrary coded proof translation. -/
theorem fixedAccepted {m : Peanis.Theory} {p : Peanis.Form} {d : Peanis.Proof} (h : Peanis.accept m p d=true) :
    ∃ a b k : V, traceRel (codeM (A:=Nat) m : V) (codeF (A:=Nat) p : V) (codeD (A:=Nat) d : V) a b k := by
  obtain ⟨a,b,k,hk⟩ := Peanis.Self.FirstOrderTrace.Flatten.accept_hasTrace h
  have hnat := (traceOpen_nat_check (codeM (A:=Nat) m) (codeF (A:=Nat) p) (codeD (A:=Nat) d) a b k).mpr hk
  have hmodel := (Arithmetic.models_iff_of_Sigma0 (V:=V) PeanisBridge.TraceBoundedGenerator.bTraceOpen.sigma_prop (e:=![k,b,a,codeD (A:=Nat) d,codeF (A:=Nat) p,codeM (A:=Nat) m])).mpr hnat
  have he : (Nat.cast ∘ (![k,b,a,codeD (A:=Nat) d,codeF (A:=Nat) p,codeM (A:=Nat) m] : Fin 6→Nat)) =
       ![(k:V),(b:V),(a:V),(codeD (A:=Nat) d:V),(codeF (A:=Nat) p:V),(codeM (A:=Nat) m:V)] := by
    simp [Matrix.comp_vecCons',Function.comp_def,Matrix.constant_eq_singleton]
  rw [he] at hmodel
  exact ⟨(a:V),(b:V),(k:V),(traceOpen_native (codeM (A:=Nat) m : V) (codeF (A:=Nat) p : V) (codeD (A:=Nat) d : V) a b k).mp hmodel⟩

/-- A concrete actual canonical PA-minus axiom (additive zero) and its
    literal Peanis derivation. -/
def addZeroForm : Peanis.Form := .allN (.eq (.add (.var 0) .zero) (.var 0))
def addZeroProof : Peanis.Proof := .genN (.law (.addZero (.var 0)))

theorem addZero_accepted : Peanis.accept .pa addZeroForm addZeroProof=true := by decide +kernel

theorem addZero_tau : closedTau addZeroForm = PeanoMinus.Axiom.addZero := by
  simp [closedTau,addZeroForm,tauForm,tauTerm,zeroT,PeanoMinus.Axiom.addZero]
  apply congrArg Semiformula.all
  congr 1
  funext i
  obtain ⟨i,hi⟩ := i
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl|rfl
  · simp [Function.comp_def]
    congr 1
    funext j
    obtain ⟨j,hj⟩:=j
    have hh : j=0 ∨ j=1 := by omega
    rcases hh with rfl|rfl
    · simp [Rew.bindAux]
    · simp [Rew.bindAux]
      change _ = Semiterm.Operator.const (Semiterm.Operator.numeral ℒₒᵣ 0)
      simp [Semiterm.Operator.const,Semiterm.Operator.operator,Semiterm.Operator.numeral,Semiterm.Operator.Zero.term_eq]
      rfl
  · simp [Function.comp_def]

theorem addZero_native_trace : ∃ a b k : V,
    traceRel (codeM (A:=Nat) .pa : V) (codeF (A:=Nat) addZeroForm : V) (codeD (A:=Nat) addZeroProof : V) a b k := fixedAccepted addZero_accepted

end PeanisBridge.FixedAxiomTrace

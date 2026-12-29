import Foundation.FirstOrder.Tarski.Basic
import Peanis.Self.FirstOrderArbitrarySound

namespace PeanisBridge
open FFL FFL.FirstOrder
open Peanis.Self.FirstOrderModel
open Language

def zeroT {ξ : Type} {n : Nat} : Semiterm ℒₒᵣ ξ n := .func ORing.Func.zero ![]
def oneT {ξ : Type} {n : Nat} : Semiterm ℒₒᵣ ξ n := .func ORing.Func.one ![]

def tauTerm {ξ : Type} (outside : Nat→Option ξ) (n : Nat) : Peanis.Term → Semiterm ℒₒᵣ ξ n
  | .var i => if h : i<n then .bvar ⟨i,h⟩ else
      match outside (i-n) with
      | some x => .fvar x
      | none => zeroT
  | .zero => zeroT
  | .succ t => .func ORing.Func.add ![tauTerm outside n t,oneT]
  | .add t u => .func ORing.Func.add ![tauTerm outside n t,tauTerm outside n u]
  | .mul t u => .func ORing.Func.mul ![tauTerm outside n t,tauTerm outside n u]

def tauForm {ξ : Type} (outside : Nat→Option ξ) (n : Nat) : Peanis.Form → Semiformula ℒₒᵣ ξ n
  | .bot => .falsum
  | .eq t u => .rel ORing.Rel.eq ![tauTerm outside n t,tauTerm outside n u]
  | .imp p q => .or (∼(tauForm outside n p)) (tauForm outside n q)
  | .allN p => .all (tauForm outside (n+1) p)
  | .mem _ _ => .falsum
  | .allS _ => .falsum

def closedTau (p : Peanis.Form) : Sentence ℒₒᵣ :=
  tauForm (fun _=>none) 0 p

def structureOf {V : Type} (o : Ops V) (one : V) (lt : V→V→Prop) : Tarski.Structure ℒₒᵣ V where
  func := fun _ f =>
    match f with
    | ORing.Func.zero => fun _=>o.zero
    | ORing.Func.one => fun _=>one
    | ORing.Func.add => fun v=>o.add (v 0) (v 1)
    | ORing.Func.mul => fun v=>o.mul (v 0) (v 1)
  rel := fun _ r =>
    match r with
    | ORing.Rel.eq => fun v=>v 0=v 1
    | ORing.Rel.lt => fun v=>lt (v 0) (v 1)

-- Explicit-structure compatibility adapters for the modern Foundation API.
def valIn {ξ V : Type} {n : Nat} (t : Semiterm ℒₒᵣ ξ n)
    (s : Tarski.Structure ℒₒᵣ V) (e : Fin n→V) (ε : ξ→V) : V :=
  @Semiterm.val n ξ ℒₒᵣ V s e ε t

def evalIn {ξ V : Type} {n : Nat} (s : Tarski.Structure ℒₒᵣ V)
    (e : Fin n→V) (ε : ξ→V) (p : Semiformula ℒₒᵣ ξ n) : Prop :=
  @Semiformula.Eval ξ ℒₒᵣ V n s e ε p

def rhoOf {ξ V : Type} {n : Nat} (o : Ops V) (outside : Nat→Option ξ)
    (e : Fin n→V) (ε : ξ→V) (i : Nat) : V :=
  if h : i<n then e ⟨i,h⟩ else
    match outside (i-n) with
    | some x => ε x
    | none => o.zero

theorem rhoOf_push {ξ V : Type} {n : Nat} (o : Ops V) (outside : Nat→Option ξ)
    (e : Fin n→V) (ε : ξ→V) (x : V) :
    rhoOf o outside (x :> e) ε = Peanis.push x (rhoOf o outside e ε) := by
  funext i
  cases i with
  | zero => simp [rhoOf,Peanis.push]
  | succ i =>
    by_cases h : i<n
    · simp [rhoOf,Peanis.push,h]
    · simp [rhoOf,Peanis.push,h]

theorem tauTerm_val {ξ V : Type} (o : Ops V) (one : V) (lt : V→V→Prop)
    (hs : ∀x, o.add x one=o.succ x) (outside : Nat→Option ξ)
    {n : Nat} (e : Fin n→V) (ε : ξ→V) (t : Peanis.Term) :
    valIn (tauTerm outside n t) (structureOf o one lt) e ε =
      termVal o (rhoOf o outside e ε) t := by
  induction t with
  | var i =>
    unfold tauTerm termVal rhoOf
    split
    · rfl
    · split <;> rfl
  | zero => rfl
  | succ t ih =>
    change o.add (valIn (tauTerm outside n t) _ e ε) one = _
    rw [ih,hs]
    rfl
  | add t u it iu =>
    change o.add (valIn (tauTerm outside n t) _ e ε) (valIn (tauTerm outside n u) _ e ε) = _
    rw [it,iu]
    rfl
  | mul t u it iu =>
    change o.mul (valIn (tauTerm outside n t) _ e ε) (valIn (tauTerm outside n u) _ e ε) = _
    rw [it,iu]
    rfl

theorem tauForm_eval {ξ V : Type} (o : Ops V) (one : V) (lt : V→V→Prop)
    (hs : ∀x, o.add x one=o.succ x) (outside : Nat→Option ξ)
    {n : Nat} (e : Fin n→V) (ε : ξ→V) (p : Peanis.Form) :
    evalIn (structureOf o one lt) e ε (tauForm outside n p) ↔
      truth o (rhoOf o outside e ε) p := by
  classical
  induction p generalizing n with
  | bot => rfl
  | eq t u =>
    change (valIn (tauTerm outside n t) _ e ε=valIn (tauTerm outside n u) _ e ε) ↔ _
    rw [tauTerm_val o one lt hs outside e ε t,tauTerm_val o one lt hs outside e ε u]
    rfl
  | mem t i => rfl
  | allS p ih => rfl
  | imp p q ip iq =>
    change (Semiformula.EvalAux (structureOf o one lt) ε e (∼(tauForm outside n p)) ∨
      Semiformula.EvalAux (structureOf o one lt) ε e (tauForm outside n q)) ↔ _
    rw [Semiformula.EvalAux_neg]
    change (¬evalIn (structureOf o one lt) e ε (tauForm outside n p) ∨
      evalIn (structureOf o one lt) e ε (tauForm outside n q)) ↔ _
    rw [ip,iq]
    exact imp_iff_not_or.symm
  | allN p ih =>
    change (∀x:V, evalIn (structureOf o one lt) (x :> e) ε
      (tauForm outside (n+1) p)) ↔ ∀ x:V,truth o (Peanis.push x (rhoOf o outside e ε)) p
    constructor
    · intro h x
      rw [←rhoOf_push]
      exact (ih (x :> e)).mp (h x)
    · intro h x
      apply (ih (x :> e)).mpr
      rw [rhoOf_push]
      exact h x

/-- Closed τ uses the ordinary empty free-variable sort. Any ill-scoped
    variables are mapped to zero by the total translator; callers must bind
    this to the actual Peanis scope/first-order gates for sentence claims. -/
theorem closedTau_eval {V : Type} (o : Ops V) (one : V) (lt : V→V→Prop)
    (hs : ∀x, o.add x one=o.succ x) (p : Peanis.Form) :
    evalIn (structureOf o one lt) ![] Empty.elim (closedTau p) ↔
      truth o (fun _=>o.zero) p := by
  have h := tauForm_eval o one lt hs (ξ:=Empty) (fun _=>none) ![] Empty.elim p
  have eq : rhoOf o (fun _ => (none : Option Empty)) (![] : Fin 0→V) Empty.elim =
      (fun _=>o.zero) := by
    funext i
    simp [rhoOf]
  rw [eq] at h
  exact h

/-- Actual translation of any Peanis theorem into a Foundation sentence
    satisfied by every explicitly presented PAFOModel. Connecting this model
    class to Foundation's own PA theories is a separate next gate. -/
theorem translatedDerives_valid {V : Type} (o : Ops V) (one : V) (lt : V→V→Prop)
    (hs : ∀x, o.add x one=o.succ x) (model : PAFOModel o)
    (dne : ∀ P:Prop, (¬¬P)→P) {p : Peanis.Form} (h : Peanis.Derives .pa [] p) :
    evalIn (structureOf o one lt) ![] Empty.elim (closedTau p) :=
  (closedTau_eval o one lt hs p).mpr (theorem_valid o model dne h (fun _=>o.zero))

end PeanisBridge

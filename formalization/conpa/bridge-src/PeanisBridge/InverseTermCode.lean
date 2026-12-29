import PeanisBridge.FixedEqualityAxioms
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/- The polynomial Peanis numerical code is constructed by Foundation's
   model-internal term recursion, including nonstandard term codes. -/
namespace PeanisBridge.InverseTermCode
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (zeroIndex oneIndex addIndex mulIndex zeroIndex_ne_oneIndex addIndex_ne_mulIndex
  quote_func_zero quote_func_one quote_func_add quote_func_mul qqAdd qqMul qqZero_eq_qqFunc
  qqOne_eq_qqFunc)
open PeanisBridge.InverseSyntax Peanis.Self
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def forkV (a b : V) : V := (a+b)*(a+b)+a

def blueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z n. y = z * z”
  fvar := .mkSigma “y x n. y = (n + x) * (n + x)”
  func := .mkSigma
    “y k f v v' n.
      (k = 0 ∧ f = ↑zeroIndex → y = 2) ∧
      (k = 0 ∧ f = ↑oneIndex → y = 18) ∧
      (k = 2 ∧ f = ↑addIndex → ∃ a, !nthDef a v' 0 ∧ ∃ b, !nthDef b v' 1 ∧
          ∃ q, q = (a + b) * (a + b) + a ∧ y = (3 + q) * (3 + q) + 3) ∧
      (k = 2 ∧ f = ↑mulIndex → ∃ a, !nthDef a v' 0 ∧ ∃ b, !nthDef b v' 1 ∧
          ∃ q, q = (a + b) * (a + b) + a ∧ y = (4 + q) * (4 + q) + 4) ∧
      (¬(k = 0 ∧ f = ↑zeroIndex) → ¬(k = 0 ∧ f = ↑oneIndex) → ¬(k = 2 ∧ f = ↑addIndex) →
        ¬(k = 2 ∧ f = ↑mulIndex) → y = 0)”

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z) := z*z
  fvar (param x) := (param 0+x)*(param 0+x)
  func (_ k f _ v') :=
    if k=0 ∧ f=zeroIndex then 2
    else if k=0 ∧ f=oneIndex then 18
    else if k=2 ∧ f=addIndex then forkV 3 (forkV v'.[0] v'.[1])
    else if k=2 ∧ f=mulIndex then forkV 4 (forkV v'.[0] v'.[1])
    else 0
  bvar_defined := .mk fun v => by simp [blueprint]
  fvar_defined := .mk fun v => by simp [blueprint]
  func_defined := .mk fun v => by
    simp only [blueprint]
    split_ifs <;> simp_all [forkV,zeroIndex_ne_oneIndex.symm,addIndex_ne_mulIndex.symm]
    tauto

noncomputable def sigmaTermCode (n t : V) : V := construction.result ℒₒᵣ ![n] t
noncomputable def sigmaTermCodeVec (n k v : V) : V := construction.resultVec ℒₒᵣ ![n] k v

noncomputable def sigmaTermCodeGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint.result ℒₒᵣ).rew <| Rew.subst ![#0,#2,#1]

instance sigmaTermCode.defined : 𝚺ᴬ₁-Function₂ (sigmaTermCode : V→V→V) via sigmaTermCodeGraph := .mk fun v => by
  simpa [sigmaTermCodeGraph,sigmaTermCode,Matrix.constant_eq_singleton,Matrix.comp_vecCons']
    using construction.result_defined.defined ![v 0,v 2,v 1]

instance sigmaTermCode.definable : 𝚫ᴬ₁-Function₂ (sigmaTermCode : V→V→V) :=
  sigmaTermCode.defined.graph_delta.to_definable

@[simp] theorem sigmaTermCode_bvar (n z : V) : sigmaTermCode n ^#z = forkV 0 z := by
  simp [sigmaTermCode,construction,forkV]

@[simp] theorem sigmaTermCode_fvar (n x : V) : sigmaTermCode n ^&x = forkV 0 (n+x) := by
  simp [sigmaTermCode,construction,forkV]

@[simp] theorem sigmaTermCode_zero (n : V) : sigmaTermCode n (𝟎 : V) = forkV 1 0 := by
  rw [qqZero_eq_qqFunc]
  simp [sigmaTermCode,construction,forkV]
  norm_num

@[simp] theorem sigmaTermCode_one (n : V) : sigmaTermCode n (𝟏 : V) = forkV 2 (forkV 1 0) := by
  rw [qqOne_eq_qqFunc]
  simp [sigmaTermCode,construction,forkV,zeroIndex_ne_oneIndex.symm]
  norm_num

variable {n t u : V}

@[simp] theorem sigmaTermCode_add (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    sigmaTermCode n (t ^+ u) = forkV 3 (forkV (sigmaTermCode n t) (sigmaTermCode n u)) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[t,u] : V) := IsUTermVec.mkSeq₂_iff.mpr ⟨ht,hu⟩
  rw [qqAdd]
  change construction.result ℒₒᵣ ![n] (^func 2 (addIndex : V) ?[t,u]) = _
  rw [construction.result_func' (by simp) hv]
  simp [construction,sigmaTermCode]
  change forkV 3 (forkV (sigmaTermCodeVec n 2 ?[t,u]).[0] (sigmaTermCodeVec n 2 ?[t,u]).[1]) = _
  unfold sigmaTermCodeVec
  rw [construction.nth_resultVec ℒₒᵣ ![n] hv (by norm_num : (0:V)<2), construction.nth_resultVec ℒₒᵣ ![n] hv (by norm_num : (1:V)<2)]
  simp
  rfl

@[simp] theorem sigmaTermCode_mul (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    sigmaTermCode n (t ^* u) = forkV 4 (forkV (sigmaTermCode n t) (sigmaTermCode n u)) := by
  have hv : IsUTermVec ℒₒᵣ 2 (?[t,u] : V) := IsUTermVec.mkSeq₂_iff.mpr ⟨ht,hu⟩
  rw [qqMul]
  change construction.result ℒₒᵣ ![n] (^func 2 (mulIndex : V) ?[t,u]) = _
  rw [construction.result_func' (by simp) hv]
  simp [construction,sigmaTermCode,addIndex_ne_mulIndex.symm]
  change forkV 4 (forkV (sigmaTermCodeVec n 2 ?[t,u]).[0] (sigmaTermCodeVec n 2 ?[t,u]).[1]) = _
  unfold sigmaTermCodeVec
  rw [construction.nth_resultVec ℒₒᵣ ![n] hv (by norm_num : (0:V)<2), construction.nth_resultVec ℒₒᵣ ![n] hv (by norm_num : (1:V)<2)]
  simp
  rfl


@[simp] theorem indexNat (n : Nat) : Peanis.Self.index (A:=Nat) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => change (Peanis.Self.index (A:=Nat) n).succ = n.succ; rw [ih]

theorem castPair (a b : Nat) : ((Peanis.Self.pairing a b : Nat) : V) = forkV (a:V) (b:V) := by
  simp [Peanis.Self.pairing,forkV,Nat.cast_add,Nat.cast_mul]

@[simp] theorem castFork (a b : Nat) : ((Peanis.Self.Algebra.fork a b : Nat) : V) = forkV (a:V) (b:V) := castPair a b

/-- The internal translator has the exact old Peanis code on every standard
    quoted term, including free variables whose indices start at binder depth. -/
theorem sigmaTermCode_quote {k : Nat} (t : SyntacticSemiterm ℒₒᵣ k) :
    sigmaTermCode (k:V) (⌜t⌝ : V) =
      (Peanis.Self.codeT (A:=Nat) (sigmaTerm id t) : V) := by
  induction t with
  | bvar x =>
    rw [Semiterm.quote_bvar,sigmaTermCode_bvar]
    change forkV 0 (↑x.val) = ((Peanis.Self.pairing (Peanis.Self.index (A:=Nat) 0) (Peanis.Self.index (A:=Nat) x.val) : Nat) : V)
    simp [castPair,indexNat]
  | fvar x =>
    rw [Semiterm.quote_fvar,sigmaTermCode_fvar]
    change forkV 0 ((k:V)+(x:V)) = ((Peanis.Self.pairing (Peanis.Self.index (A:=Nat) 0) (Peanis.Self.index (A:=Nat) (k+x)) : Nat) : V)
    simp [castPair,indexNat,Nat.cast_add]
  | @func ar f v ih =>
    match ar, f, v, ih with
    | 0, .zero, v, _ =>
      simp [Semiterm.quote_func,quote_func_zero,← qqZero_eq_qqFunc,sigmaTerm,Peanis.Self.codeT,castFork,indexNat]
    | 0, .one, v, _ =>
      simp [Semiterm.quote_func,quote_func_one,← qqOne_eq_qqFunc,sigmaTerm,Peanis.Self.codeT,castFork,indexNat]
    | 2, .add, v, ih =>
      have heq : (⌜(FirstOrder.Semiterm.func .add v : SyntacticSemiterm ℒₒᵣ k)⌝ : V) =
          ⌜v 0⌝ ^+ ⌜v 1⌝ := by
        simp [Semiterm.quote_func,qqAdd,quote_func_add,Matrix.vecHead,Matrix.vecTail]
        exact ⟨rfl,rfl⟩
      have h0 : IsUTerm ℒₒᵣ (⌜v 0⌝ : V) := (⌜v 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).isUTerm
      have h1 : IsUTerm ℒₒᵣ (⌜v 1⌝ : V) := (⌜v 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).isUTerm
      rw [heq,sigmaTermCode_add h0 h1,ih 0,ih 1]
      simp [sigmaTerm,Peanis.Self.codeT,castFork,indexNat]
    | 2, .mul, v, ih =>
      have heq : (⌜(FirstOrder.Semiterm.func .mul v : SyntacticSemiterm ℒₒᵣ k)⌝ : V) =
          ⌜v 0⌝ ^* ⌜v 1⌝ := by
        simp [Semiterm.quote_func,qqMul,quote_func_mul,Matrix.vecHead,Matrix.vecTail]
        exact ⟨rfl,rfl⟩
      have h0 : IsUTerm ℒₒᵣ (⌜v 0⌝ : V) := (⌜v 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).isUTerm
      have h1 : IsUTerm ℒₒᵣ (⌜v 1⌝ : V) := (⌜v 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).isUTerm
      rw [heq,sigmaTermCode_mul h0 h1,ih 0,ih 1]
      simp [sigmaTerm,Peanis.Self.codeT,castFork,indexNat]


noncomputable def sigmaTermCodeVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint.resultVec ℒₒᵣ).rew <| Rew.subst ![#0,#2,#3,#1]

instance sigmaTermCodeVec.defined : 𝚺ᴬ₁-Function₃ (sigmaTermCodeVec : V→V→V→V) via sigmaTermCodeVecGraph := .mk fun v => by
  simpa [sigmaTermCodeVecGraph,sigmaTermCodeVec,Matrix.constant_eq_singleton,Matrix.comp_vecCons']
    using construction.resultVec_defined (L:=ℒₒᵣ).defined ![v 0,v 2,v 3,v 1]

instance sigmaTermCodeVec.definable : 𝚫ᴬ₁-Function₃ (sigmaTermCodeVec : V→V→V→V) :=
  sigmaTermCodeVec.defined.graph_delta.to_definable

theorem sigmaTermCodeVec_len {n k v : V} (h : IsUTermVec ℒₒᵣ k v) :
    len (sigmaTermCodeVec n k v) = k :=
  construction.resultVec_lh ℒₒᵣ _ h

theorem sigmaTermCodeVec_nth {n k v i : V} (h : IsUTermVec ℒₒᵣ k v) (hi : i<k) :
    (sigmaTermCodeVec n k v).[i] = sigmaTermCode n v.[i] :=
  construction.nth_resultVec ℒₒᵣ _ h hi

theorem sigmaTerm_emb {k : Nat} (t : ClosedSemiterm ℒₒᵣ k) :
    sigmaTerm id (Rew.emb t : SyntacticSemiterm ℒₒᵣ k) = sigmaTerm Empty.elim t := by
  induction t with
  | bvar x => rfl
  | fvar x => exact x.elim
  | func f v ih =>
    cases f with
    | zero | one => rfl
    | add =>
      change Peanis.Term.add (sigmaTerm id (Rew.emb (v 0))) (sigmaTerm id (Rew.emb (v 1))) =
        Peanis.Term.add (sigmaTerm Empty.elim (v 0)) (sigmaTerm Empty.elim (v 1))
      rw [ih 0,ih 1]
    | mul =>
      change Peanis.Term.mul (sigmaTerm id (Rew.emb (v 0))) (sigmaTerm id (Rew.emb (v 1))) =
        Peanis.Term.mul (sigmaTerm Empty.elim (v 0)) (sigmaTerm Empty.elim (v 1))
      rw [ih 0,ih 1]

theorem sigmaTermCode_closedQuote {k : Nat} (t : ClosedSemiterm ℒₒᵣ k) :
    sigmaTermCode (k:V) (⌜t⌝ : V) = (Peanis.Self.codeT (A:=Nat) (sigmaTerm Empty.elim t) : V) := by
  rw [Semiterm.empty_quote_def,sigmaTermCode_quote,sigmaTerm_emb]

end PeanisBridge.InverseTermCode

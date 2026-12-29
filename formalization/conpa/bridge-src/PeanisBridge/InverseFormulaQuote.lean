import PeanisBridge.InverseFormulaCode
import PeanisBridge.AxiomCodeSplit

namespace PeanisBridge.InverseFormulaQuote
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.InverseSyntax Peanis.Self
open Arithmetic (eqIndex ltIndex eqIndex_ne_ltIndex)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem sigmaTerm_bShift {ξ : Type} (ι : ξ→Nat) {n : Nat} (t : ArithmeticSemiterm ξ n) :
    sigmaTerm ι (Rew.bShift t) = (sigmaTerm ι t).up := by
  induction t with
  | bvar i => rfl
  | fvar x => simp [sigmaTerm,Peanis.Term.up,Peanis.Term.sub,Rew.bShift,Nat.add_assoc,Nat.add_comm 1 (ι x)]
  | func f v ih =>
    cases f with
    | zero | one => rfl
    | add =>
      change Peanis.Term.add (sigmaTerm ι (Rew.bShift (v 0))) (sigmaTerm ι (Rew.bShift (v 1))) =
        Peanis.Term.add (sigmaTerm ι (v 0)).up (sigmaTerm ι (v 1)).up
      rw [ih 0,ih 1]
    | mul =>
      change Peanis.Term.mul (sigmaTerm ι (Rew.bShift (v 0))) (sigmaTerm ι (Rew.bShift (v 1))) =
        Peanis.Term.mul (sigmaTerm ι (v 0)).up (sigmaTerm ι (v 1)).up
      rw [ih 0,ih 1]

theorem quote_bShift {n : Nat} (t : SyntacticSemiterm ℒₒᵣ n) :
    (⌜Rew.bShift t⌝ : V) = termBShift ℒₒᵣ (⌜t⌝ : V) := by
  simp [Semiterm.quote_def]

@[simp] theorem relCode_eq (n t u : V) :
    relCode n (eqIndex:V) ?[t,u] = eqCode (sigmaTermCode n t) (sigmaTermCode n u) := by
  simp [relCode]

@[simp] theorem relCode_lt (n t u : V) :
    relCode n (ltIndex:V) ?[t,u] =
      lessCode (sigmaTermCode (n+1) (termBShift ℒₒᵣ t)) (sigmaTermCode (n+1) (termBShift ℒₒᵣ u)) := by
  simp [relCode,eqIndex_ne_ltIndex.symm]

@[simp] theorem castBotCode : (codeF (A:=Nat) .bot : V) = 0 := by
  change ((Peanis.Self.Algebra.fork (Peanis.Self.index (A:=Nat) 0) (Peanis.Self.index (A:=Nat) 0):Nat):V)=0
  simp [forkV]

@[simp] theorem castEqCode (a b : Peanis.Term) :
    (codeF (A:=Nat) (.eq a b) : V) = eqCode (codeT (A:=Nat) a:V) (codeT (A:=Nat) b:V) := by
  simp [codeF,eqCode,castFork,indexNat]

@[simp] theorem castImpCode (p q : Peanis.Form) :
    (codeF (A:=Nat) (.imp p q) : V) = impCode (codeF (A:=Nat) p:V) (codeF (A:=Nat) q:V) := by
  simp [codeF,impCode,castFork,indexNat]

@[simp] theorem castAllCode (p : Peanis.Form) :
    (codeF (A:=Nat) (.allN p) : V) = allCode (codeF (A:=Nat) p:V) := by
  simp [codeF,allCode,castFork,indexNat]

@[simp] theorem castNegCode (p : Peanis.Form) :
    (codeF (A:=Nat) p.neg : V) = negCode (codeF (A:=Nat) p:V) := by
  simp [Peanis.Form.neg,negCode]

@[simp] theorem castAndCode (p q : Peanis.Form) :
    (codeF (A:=Nat) (p.conj q) : V) = andCode (codeF (A:=Nat) p:V) (codeF (A:=Nat) q:V) := by
  simp [Peanis.Form.conj,andCode,negCode]

@[simp] theorem castExCode (p : Peanis.Form) :
    (codeF (A:=Nat) p.exN : V) = exCode (codeF (A:=Nat) p:V) := by
  simp [Peanis.Form.exN,Peanis.Form.neg,exCode,negCode]

@[simp] theorem castLessCode (a b : Peanis.Term) :
    (codeF (A:=Nat) (lessForm a b) : V) =
      lessCode (codeT (A:=Nat) a.up:V) (codeT (A:=Nat) b.up:V) := by
  simp [lessForm,lessCode,codeT,castFork,indexNat,forkV]

theorem relCode_quote_eq {k} (t u : SyntacticSemiterm ℒₒᵣ k) :
    relCode (k:V) (eqIndex:V) ?[(⌜t⌝:V),⌜u⌝] =
      (codeF (A:=Nat) (.eq (sigmaTerm id t) (sigmaTerm id u)) : V) := by
  simp [sigmaTermCode_quote]

theorem relCode_quote_lt {k} (t u : SyntacticSemiterm ℒₒᵣ k) :
    relCode (k:V) (ltIndex:V) ?[(⌜t⌝:V),⌜u⌝] =
      (codeF (A:=Nat) (lessForm (sigmaTerm id t) (sigmaTerm id u)) : V) := by
  rw [relCode_lt,← quote_bShift t,← quote_bShift u,← Nat.cast_succ,
    sigmaTermCode_quote,sigmaTermCode_quote,sigmaTerm_bShift,sigmaTerm_bShift,castLessCode]


theorem quoteVec2 {k : Nat} (v : Fin 2→SyntacticSemiterm ℒₒᵣ k) :
    (Bootstrapping.SemitermVec.val fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ k)) =
      ?[(⌜v 0⌝ : V),⌜v 1⌝] := by
  simp [Matrix.vecHead,Matrix.vecTail]
  exact ⟨rfl,rfl⟩

theorem quoteUTerm {k : Nat} (t : SyntacticSemiterm ℒₒᵣ k) :
    IsUTerm ℒₒᵣ (⌜t⌝ : V) := (⌜t⌝ : Bootstrapping.Semiterm V ℒₒᵣ k).isUTerm

theorem quoteUFormula {k : Nat} (p : Semiproposition ℒₒᵣ k) :
    IsUFormula ℒₒᵣ (⌜p⌝ : V) := (Semiformula.quote_isSemiformula p).isUFormula

theorem sigmaFormulaCode_quote {k : Nat} (p : Semiproposition ℒₒᵣ k) :
    sigmaFormulaCode (k:V) (⌜p⌝ : V) =
      (Peanis.Self.codeF (A:=Nat) (sigmaForm id p) : V) := by
  induction p with
  | verum =>
    rename_i n
    change sigmaFormulaCode (n:V) (^⊤ : V) = _
    simp [sigmaForm]
  | falsum =>
    rename_i n
    change sigmaFormulaCode (n:V) (^⊥ : V) = _
    simp [sigmaForm]
  | rel r v =>
    rename_i n ar
    cases r with
    | eq =>
      rw [Semiformula.quote_rel,quoteVec2]
      change sigmaFormulaCode (n:V) (^rel 2 (eqIndex:V) ?[⌜v 0⌝,⌜v 1⌝]) = _
      rw [sigmaFormulaCode_rel _ (by simp) (IsUTermVec.mkSeq₂_iff.mpr ⟨quoteUTerm (v 0),quoteUTerm (v 1)⟩)]
      exact relCode_quote_eq (v 0) (v 1)
    | lt =>
      rw [Semiformula.quote_rel,quoteVec2]
      change sigmaFormulaCode (n:V) (^rel 2 (ltIndex:V) ?[⌜v 0⌝,⌜v 1⌝]) = _
      rw [sigmaFormulaCode_rel _ (by simp) (IsUTermVec.mkSeq₂_iff.mpr ⟨quoteUTerm (v 0),quoteUTerm (v 1)⟩)]
      exact relCode_quote_lt (v 0) (v 1)
  | nrel r v =>
    rename_i n ar
    cases r with
    | eq =>
      rw [Semiformula.quote_nrel,quoteVec2]
      change sigmaFormulaCode (n:V) (^nrel 2 (eqIndex:V) ?[⌜v 0⌝,⌜v 1⌝]) = _
      rw [sigmaFormulaCode_nrel _ (by simp) (IsUTermVec.mkSeq₂_iff.mpr ⟨quoteUTerm (v 0),quoteUTerm (v 1)⟩),
        relCode_quote_eq]
      simp [sigmaForm,sigmaRel]
    | lt =>
      rw [Semiformula.quote_nrel,quoteVec2]
      change sigmaFormulaCode (n:V) (^nrel 2 (ltIndex:V) ?[⌜v 0⌝,⌜v 1⌝]) = _
      rw [sigmaFormulaCode_nrel _ (by simp) (IsUTermVec.mkSeq₂_iff.mpr ⟨quoteUTerm (v 0),quoteUTerm (v 1)⟩),
        relCode_quote_lt]
      simp [sigmaForm,sigmaRel]
  | and p q ip iq =>
    rename_i n
    change sigmaFormulaCode (n:V) ((⌜p⌝:V) ^⋏ ⌜q⌝) = _
    rw [sigmaFormulaCode_and _ (quoteUFormula p) (quoteUFormula q),ip,iq]
    simp [sigmaForm]
  | or p q ip iq =>
    rename_i n
    change sigmaFormulaCode (n:V) ((⌜p⌝:V) ^⋎ ⌜q⌝) = _
    rw [sigmaFormulaCode_or _ (quoteUFormula p) (quoteUFormula q),ip,iq]
    simp [sigmaForm,orCode]
  | all p ih =>
    rename_i n
    change sigmaFormulaCode (n:V) (^∀ (⌜p⌝:V)) = _
    rw [sigmaFormulaCode_all _ (quoteUFormula p),← Nat.cast_succ,ih]
    simp [sigmaForm]
  | exs p ih =>
    rename_i n
    change sigmaFormulaCode (n:V) (^∃ (⌜p⌝:V)) = _
    rw [sigmaFormulaCode_ex _ (quoteUFormula p),← Nat.cast_succ,ih]
    simp [sigmaForm]


theorem sigmaRel_emb {n ar : Nat} (r : Language.ORing.Rel ar)
    (v : Fin ar→ClosedSemiterm ℒₒᵣ n) :
    sigmaRel id r (fun i => (Rew.emb (v i) : SyntacticSemiterm ℒₒᵣ n)) =
      sigmaRel Empty.elim r v := by
  cases r <;> simp [sigmaRel,sigmaTerm_emb]

theorem sigmaForm_emb {n : Nat} (p : ArithmeticSemisentence n) :
    sigmaForm id (Rewriting.emb p : Semiproposition ℒₒᵣ n) = sigmaForm Empty.elim p := by
  induction p with
  | verum | falsum => rfl
  | rel r v => exact sigmaRel_emb r v
  | nrel r v => exact congrArg Peanis.Form.neg (sigmaRel_emb r v)
  | and p q ip iq =>
    change (sigmaForm id (Rewriting.emb p)).conj (sigmaForm id (Rewriting.emb q)) =
      (sigmaForm Empty.elim p).conj (sigmaForm Empty.elim q)
    rw [ip,iq]
  | or p q ip iq =>
    change Peanis.Form.imp (sigmaForm id (Rewriting.emb p)).neg (sigmaForm id (Rewriting.emb q)) =
      Peanis.Form.imp (sigmaForm Empty.elim p).neg (sigmaForm Empty.elim q)
    rw [ip,iq]
  | all p ih =>
    have he : (Rewriting.emb (FirstOrder.Semiformula.all p) : Semiproposition ℒₒᵣ _) = .all (Rewriting.emb p) := by
      change Rew.emb ▹ (∀¹ p) = ∀¹ (Rew.emb ▹ p)
      rw [Rewriting.app_all,Rew.q_emb]
    rw [he]
    change Peanis.Form.allN (sigmaForm id (Rewriting.emb p)) =
      Peanis.Form.allN (sigmaForm Empty.elim p)
    rw [ih]
  | exs p ih =>
    have he : (Rewriting.emb (FirstOrder.Semiformula.exs p) : Semiproposition ℒₒᵣ _) = .exs (Rewriting.emb p) := by
      change Rew.emb ▹ (∃¹ p) = ∃¹ (Rew.emb ▹ p)
      rw [Rewriting.app_exs,Rew.q_emb]
    rw [he]
    change (sigmaForm id (Rewriting.emb p)).exN = (sigmaForm Empty.elim p).exN
    rw [ih]

theorem sigmaFormulaCode_closedQuote {n : Nat} (p : ArithmeticSemisentence n) :
    sigmaFormulaCode (n:V) (⌜p⌝ : V) =
      (Peanis.Self.codeF (A:=Nat) (sigmaForm Empty.elim p) : V) := by
  rw [Sentence.quote_def,sigmaFormulaCode_quote,sigmaForm_emb]

open PeanisBridge.TraceModelRelation PeanisBridge.FixedEqualityAxioms

/-- Close the actual finite axiom branch of the internal canonical PA
    derivation root using the new model-internal formula-code translator. -/
theorem fixedPAminusCodeNative {p : V} (h : ∃ σ ∈ 𝗣𝗔⁻, p = (⌜σ⌝ : V)) :
    ∃ d a b k : V, traceRel (codeM (A:=Nat) .pa : V)
      (sigmaFormulaCode 0 p) d a b k := by
  obtain ⟨σ,hσ,rfl⟩ := h
  rw [show (0:V) = ((0:Nat):V) by simp,sigmaFormulaCode_closedQuote]
  exact fixedPAminusNative hσ

/-- Actual root-witness splitter, now phrased at the internal numeric
    Peanis formula translation. Only the arbitrary induction branch remains. -/
theorem rootCodeFixedOrInduction {w p : V} (h : 𝗣𝗔.IsAxiomWitness w p) :
    (∃ d a b k : V, traceRel (codeM (A:=Nat) .pa : V)
      (sigmaFormulaCode 0 p) d a b k) ∨ InductionR (fun _=>True) p := by
  rcases PeanisBridge.AxiomCodeSplit.rootCodeSplit h with h|h
  · exact .inl (fixedPAminusCodeNative h)
  · exact .inr h

end PeanisBridge.InverseFormulaQuote

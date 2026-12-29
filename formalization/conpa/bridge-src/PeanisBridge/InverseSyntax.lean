import PeanisBridge.FixedAxiomTrace

namespace PeanisBridge.InverseSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge Peanis.Self.FirstOrderModel
open Language
set_option linter.unusedSectionVars false
set_option maxRecDepth 16384

/-- External inverse translation, preserving bound indices and explicitly
    locating free indices after the current binder depth. This is not yet an
    internal code translator for arbitrary Foundation model numbers. -/
def sigmaTerm {ξ : Type} (ι : ξ→Nat) {n : Nat} : ArithmeticSemiterm ξ n → Peanis.Term
  | .bvar j => .var j.val
  | .fvar x => .var (n+ι x)
  | .func ORing.Func.zero _ => .zero
  | .func ORing.Func.one _ => .succ .zero
  | .func ORing.Func.add v => .add (sigmaTerm ι (v 0)) (sigmaTerm ι (v 1))
  | .func ORing.Func.mul v => .mul (sigmaTerm ι (v 0)) (sigmaTerm ι (v 1))

def lessForm (a b : Peanis.Term) : Peanis.Form := .exN (.eq (.add (.succ a.up) (.var 0)) b.up)

def sigmaRel {ξ : Type} (ι : ξ→Nat) {n arity : Nat} : (r : Language.ORing.Rel arity) → (Fin arity→ArithmeticSemiterm ξ n) → Peanis.Form
  | ORing.Rel.eq,v => .eq (sigmaTerm ι (v 0)) (sigmaTerm ι (v 1))
  | ORing.Rel.lt,v => lessForm (sigmaTerm ι (v 0)) (sigmaTerm ι (v 1))

def sigmaForm {ξ : Type} (ι : ξ→Nat) {n : Nat} : ArithmeticSemiformula ξ n → Peanis.Form
  | .verum => .imp .bot .bot
  | .falsum => .bot
  | .rel r v => sigmaRel ι r v
  | .nrel r v => .neg (sigmaRel ι r v)
  | .and p q => .conj (sigmaForm ι p) (sigmaForm ι q)
  | .or p q => .imp (.neg (sigmaForm ι p)) (sigmaForm ι q)
  | .all p => .allN (sigmaForm ι p)
  | .exs p => .exN (sigmaForm ι p)

def sigmaSentence (p : ArithmeticSentence) : Peanis.Form := sigmaForm Empty.elim p

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

abbrev envIn {n : Nat} (e : Fin n→V) (ρ : Nat→V) : Nat→V := rhoOf (modelOps V) some e ρ

theorem envIn_push {n} (e : Fin n→V) (ρ : Nat→V) (x : V) : envIn (x :> e) ρ=Peanis.push x (envIn e ρ) :=
  rhoOf_push (modelOps V) some e ρ x

theorem sigmaTerm_val {ξ : Type} (ι : ξ→Nat) {n} (t : ArithmeticSemiterm ξ n) (e : Fin n→V) (ρ : Nat→V) :
    termVal (modelOps V) (envIn e ρ) (sigmaTerm ι t) = t.val e (fun x=>ρ (ι x)) := by
  induction t with
  | bvar j => simp [sigmaTerm,termVal,envIn,rhoOf,j.isLt]
  | fvar x => simp [sigmaTerm,termVal,envIn,rhoOf]
  | func f v ih =>
    cases f with
    | zero => rfl
    | one => change (0:V)+1=1; simp
    | add =>
      change termVal (modelOps V) (envIn e ρ) (sigmaTerm ι (v 0)) + termVal (modelOps V) (envIn e ρ) (sigmaTerm ι (v 1)) = _
      rw [ih 0,ih 1]; rfl
    | mul =>
      change termVal (modelOps V) (envIn e ρ) (sigmaTerm ι (v 0)) * termVal (modelOps V) (envIn e ρ) (sigmaTerm ι (v 1)) = _
      rw [ih 0,ih 1]; rfl

theorem lessForm_truth (ρ : Nat→V) (a b : Peanis.Term) : truth (modelOps V) ρ (lessForm a b) ↔
    termVal (modelOps V) ρ a < termVal (modelOps V) ρ b := by
  classical
  unfold lessForm Peanis.Form.exN Peanis.Form.neg
  simp only [truth,termVal,termVal_up,Peanis.push]
  change (¬∀ x : V, ¬((termVal (modelOps V) ρ a+1)+x=termVal (modelOps V) ρ b)) ↔ _
  rw [Classical.not_forall]
  simp only [not_not]
  exact PeanisBridge.TraceBounds.succWitnessLT _ _

theorem sigmaRel_truth {ξ : Type} (ι : ξ→Nat) {n arity} (r : Language.ORing.Rel arity) (v : Fin arity→ArithmeticSemiterm ξ n)
    (e : Fin n→V) (ρ : Nat→V) : truth (modelOps V) (envIn e ρ) (sigmaRel ι r v) ↔ Semiformula.Eval e (fun x=>ρ (ι x)) (.rel r v) := by
  cases r with
  | eq =>
    change (termVal (modelOps V) (envIn e ρ) (sigmaTerm ι (v 0))=termVal (modelOps V) (envIn e ρ) (sigmaTerm ι (v 1))) ↔ _
    rw [sigmaTerm_val,sigmaTerm_val]; rfl
  | lt =>
    change truth (modelOps V) (envIn e ρ) (lessForm (sigmaTerm ι (v 0)) (sigmaTerm ι (v 1))) ↔ _
    rw [lessForm_truth,sigmaTerm_val,sigmaTerm_val]; rfl

theorem sigmaForm_truth {ξ : Type} (ι : ξ→Nat) {n} (p : ArithmeticSemiformula ξ n) (e : Fin n→V) (ρ : Nat→V) :
    truth (modelOps V) (envIn e ρ) (sigmaForm ι p) ↔ Semiformula.Eval e (fun x=>ρ (ι x)) p := by
  classical
  induction p generalizing ρ with
  | verum => change (False→False) ↔ True; simp
  | falsum => rfl
  | rel r v => exact sigmaRel_truth ι r v e ρ
  | nrel r v => exact not_congr (sigmaRel_truth ι r v e ρ)
  | and p q ip iq =>
    change truth (modelOps V) (envIn e ρ) (.conj (sigmaForm ι p) (sigmaForm ι q)) ↔ _
    simp [Peanis.Form.conj,Peanis.Form.neg,truth,ip,iq]
    rfl
  | or p q ip iq =>
    change ((truth (modelOps V) (envIn e ρ) (sigmaForm ι p)→False)→truth (modelOps V) (envIn e ρ) (sigmaForm ι q)) ↔ _
    rw [ip,iq]
    change ((_ → False) → _) ↔ (_ ∨ _)
    tauto
  | all p ih =>
    change (∀x, truth (modelOps V) (Peanis.push x (envIn e ρ)) (sigmaForm ι p)) ↔ _
    constructor
    · intro h x; have hx:=h x; rw [←envIn_push] at hx; exact (ih (x :> e) ρ).mp hx
    · intro h x; rw [←envIn_push]; exact (ih (x :> e) ρ).mpr (h x)
  | exs p ih =>
    change truth (modelOps V) (envIn e ρ) (.exN (sigmaForm ι p)) ↔ _
    change (¬∀ x : V, ¬truth (modelOps V) (Peanis.push x (envIn e ρ)) (sigmaForm ι p)) ↔ ∃ x : V, Semiformula.Eval (x :> e) (fun y=>ρ (ι y)) p
    rw [Classical.not_forall]
    simp only [not_not]
    constructor
    · rintro ⟨x,hx⟩; rw [←envIn_push] at hx; exact ⟨x,(ih (x :> e) ρ).mp hx⟩
    · rintro ⟨x,hx⟩; refine ⟨x,?_⟩; rw [←envIn_push]; exact (ih (x :> e) ρ).mpr hx


theorem sigmaRel_firstOrder {ξ : Type} (ι : ξ→Nat) {n arity} (r : Language.ORing.Rel arity) (v : Fin arity→ArithmeticSemiterm ξ n) :
    (sigmaRel ι r v).firstOrder=true := by cases r <;> rfl

theorem sigmaForm_firstOrder {ξ : Type} (ι : ξ→Nat) {n} (p : ArithmeticSemiformula ξ n) : (sigmaForm ι p).firstOrder=true := by
  induction p with
  | rel r v => exact sigmaRel_firstOrder ι r v
  | nrel r v => simp [sigmaForm,Peanis.Form.neg,Peanis.Form.firstOrder,sigmaRel_firstOrder]
  | verum | falsum => rfl
  | and p q ip iq | or p q ip iq => simp [sigmaForm,Peanis.Form.conj,Peanis.Form.neg,Peanis.Form.firstOrder,ip,iq]
  | all p ih => exact ih
  | exs p ih => simp [sigmaForm,Peanis.Form.exN,Peanis.Form.neg,Peanis.Form.firstOrder,ih]

theorem scopedUp {n : Nat} (t : Peanis.Term) (h : t.scoped n=true) : t.up.scoped (n+1)=true := by
  induction t with
  | var i => exact decide_eq_true (Nat.succ_lt_succ (of_decide_eq_true h))
  | zero => rfl
  | succ t ih => exact ih h
  | add t u it iu | mul t u it iu =>
    have ht:=Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨it ht.1,iu ht.2⟩

theorem sigmaTerm_scoped {ξ : Type} (ι : ξ→Nat) {n k} (h : ∀x, ι x<k) (t : ArithmeticSemiterm ξ n) :
    (sigmaTerm ι t).scoped (n+k)=true := by
  induction t with
  | bvar j => exact decide_eq_true (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _))
  | fvar x => exact decide_eq_true (Nat.add_lt_add_left (h x) n)
  | func f v ih =>
    cases f with
    | zero | one => rfl
    | add | mul => exact Bool.and_eq_true_iff.mpr ⟨ih 0,ih 1⟩

theorem lessForm_scoped {n s : Nat} {a b : Peanis.Term} (ha : a.scoped n=true) (hb : b.scoped n=true) :
    (lessForm a b).scoped n s=true := by
  simp [lessForm,Peanis.Form.exN,Peanis.Form.neg,Peanis.Form.scoped,Peanis.Term.scoped,scopedUp a ha,scopedUp b hb]

theorem sigmaRel_scoped {ξ : Type} (ι : ξ→Nat) {n k s arity} (h : ∀x, ι x<k) (r : Language.ORing.Rel arity) (v : Fin arity→ArithmeticSemiterm ξ n) :
    (sigmaRel ι r v).scoped (n+k) s=true := by
  cases r with
  | eq => exact Bool.and_eq_true_iff.mpr ⟨sigmaTerm_scoped ι h (v 0),sigmaTerm_scoped ι h (v 1)⟩
  | lt => exact lessForm_scoped (sigmaTerm_scoped ι h (v 0)) (sigmaTerm_scoped ι h (v 1))

theorem sigmaForm_scoped {ξ : Type} (ι : ξ→Nat) {n k s} (h : ∀x, ι x<k) (p : ArithmeticSemiformula ξ n) :
    (sigmaForm ι p).scoped (n+k) s=true := by
  induction p with
  | rel r v => exact sigmaRel_scoped ι h r v
  | nrel r v => simp [sigmaForm,Peanis.Form.neg,Peanis.Form.scoped,sigmaRel_scoped ι h]
  | verum | falsum => rfl
  | and p q ip iq | or p q ip iq => simp [sigmaForm,Peanis.Form.conj,Peanis.Form.neg,Peanis.Form.scoped,ip,iq]
  | all p ih => simpa [sigmaForm,Peanis.Form.scoped,Nat.add_assoc,Nat.add_comm 1 k] using ih
  | exs p ih => simp [sigmaForm,Peanis.Form.exN,Peanis.Form.neg,Peanis.Form.scoped,Nat.add_assoc,Nat.add_comm 1 k] at *; exact ih

theorem sigmaSentence_scoped (p : ArithmeticSentence) : (sigmaSentence p).scoped 0 0=true :=
  sigmaForm_scoped Empty.elim (k:=0) (s:=0) (fun x=>x.elim) p

theorem sigmaSentence_firstOrder (p : ArithmeticSentence) : (sigmaSentence p).firstOrder=true := sigmaForm_firstOrder Empty.elim p

theorem sigmaSentence_tau_model (p : ArithmeticSentence) : (closedTau (sigmaSentence p)).Evalb (![] : Fin 0→V) ↔ p.Evalb (![] : Fin 0→V) := by
  have h := closedTau_eval (modelOps V) 1 (·<·) (fun _=>rfl) (sigmaSentence p)
  rw [structure_standard] at h
  have h' := sigmaForm_truth (V:=V) Empty.elim p ![] (fun _=>0)
  have he : envIn (![] : Fin 0→V) (fun _=>0) = (fun _=>(0:V)) := by funext i; simp [envIn,rhoOf]
  have hf : (fun x : Empty => (fun _=> (0:V)) (Empty.elim x : Nat)) = (Empty.elim : Empty→V) := by funext x; exact x.elim
  rw [he,hf] at h'
  exact h.trans h'

/-- External inverse syntax followed by the already established tau has the
    same meaning in every model, and the equivalence is derivable in PA-minus.
    Coded inverse translation inside a model still needs a separate proof. -/
theorem sigmaSentence_equiv_PAminus (p : ArithmeticSentence) : 𝗣𝗔⁻ ⊢ (closedTau (sigmaSentence p) 🡘 p) := by
  apply Arithmetic.complete 𝗣𝗔⁻ _
  intro M _ _
  simpa using (sigmaSentence_tau_model (V:=M) p)

end PeanisBridge.InverseSyntax

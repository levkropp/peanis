import PeanisBridge.TraceBoundedGenerator

namespace PeanisBridge.TraceBoundedAgreement
set_option linter.unusedSectionVars false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge PeanisBridge.TraceBoundedGenerator PeanisBridge.TraceBounds
open Peanis.Self.FirstOrderTrace
open Peanis.Self.FirstOrderTrace.Formula
open Peanis.Self.FirstOrderModel

/-- A generated term's de Bruijn indices advance by one under every future binder. -/
def StableAt (n : Nat) (t : T) : Prop := ∀ j, n ≤ j → t (j+1) = (t j).up

theorem StableAt.next {n t} (h : StableAt n t) : StableAt (n+1) t :=
  fun j hj=>h j (by omega)

theorem stableFresh (n : Nat) : StableAt (n+1) (fresh n) := by
  intro j hj
  unfold fresh Peanis.Term.up Peanis.Term.sub
  congr 1
  omega

theorem stableZero (n : Nat) : StableAt n zero := by intro j _; rfl

theorem numeralUp (i : Nat) : (Peanis.Self.numeral i).up = Peanis.Self.numeral i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Peanis.Term.succ ih

theorem stableLit (n k : Nat) : StableAt n (Peanis.Self.FirstOrderTrace.Formula.lit k) := by intro j _; exact (numeralUp k).symm

theorem stableSucc {n t} (h : StableAt n t) : StableAt n (succ t) := by
  intro j hj; exact congrArg Peanis.Term.succ (h j hj)

theorem stablePlus {n t u} (ht : StableAt n t) (hu : StableAt n u) : StableAt n (plus t u) := by
  intro j hj; exact congr (congrArg Peanis.Term.add (ht j hj)) (hu j hj)

theorem stableTimes {n t u} (ht : StableAt n t) (hu : StableAt n u) : StableAt n (times t u) := by
  intro j hj; exact congr (congrArg Peanis.Term.mul (ht j hj)) (hu j hj)

theorem stableCode {n σ} (h : ∀ j, StableAt n (σ j)) (c : Peanis.Self.Code) : StableAt n (codeTerm σ c) := by
  induction c with
  | slot i => exact h i
  | «lit» i => exact stableLit n i
  | inc c ih => exact stableSucc ih
  | pair x y ix iy => exact stablePlus (stableTimes (stablePlus ix iy) (stablePlus ix iy)) ix

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

abbrev O := modelOps V
abbrev tv (ρ : Nat→V) (t : T) (n : Nat) := termVal (modelOps V) ρ (t n)
abbrev tr (ρ : Nat→V) (p : F) (n : Nat) := truth (modelOps V) ρ (p n)

theorem stableVal {n t} (h : StableAt n t) (ρ : Nat→V) (x : V) :
    tv (Peanis.push x ρ) t (n+1) = tv ρ t n := by
  change termVal (modelOps V) (Peanis.push x ρ) (t (n+1)) = termVal (modelOps V) ρ (t n)
  rw [show t (n+1)=(t n).up from h n (Nat.le_refl n)]
  exact termVal_up (modelOps V) (t n) ρ x

theorem freshVal (ρ : Nat→V) (n : Nat) (x : V) : tv (Peanis.push x ρ) (fresh n) (n+1) = x := by
  change termVal (modelOps V) (Peanis.push x ρ) (.var ((n+1)-(n+1))) = x
  simp [termVal,Peanis.push]

theorem trBoth (ρ : Nat→V) (n : Nat) (p q : F) : tr ρ (both p q) n ↔ tr ρ p n ∧ tr ρ q n := by
  classical
  change truth (modelOps V) ρ (Peanis.Form.conj (p n) (q n)) ↔ _
  simp [Peanis.Form.conj,Peanis.Form.neg,truth]

theorem trEither (ρ : Nat→V) (n : Nat) (p q : F) : tr ρ (either p q) n ↔ tr ρ p n ∨ tr ρ q n := by
  classical
  change ((truth (modelOps V) ρ (p n)→False)→truth (modelOps V) ρ (q n)) ↔ _
  tauto

theorem trSome (ρ : Nat→V) (n : Nat) (p : T→F) : tr ρ (someN p) n ↔ ∃ v, tr (Peanis.push v ρ) (p (fresh n)) (n+1) := by
  classical
  change truth (modelOps V) ρ (Peanis.Form.exN (p (fresh n) (n+1))) ↔ _
  simp [Peanis.Form.exN,Peanis.Form.neg,truth]

theorem trEq (ρ : Nat→V) (n : Nat) (s t : T) : tr ρ (eq s t) n ↔ tv ρ s n = tv ρ t n := Iff.rfl

theorem trLe {n s t} (hs : StableAt n s) (ht : StableAt n t) (ρ : Nat→V) :
    tr ρ (Peanis.Self.FirstOrderTrace.Formula.le s t) n ↔ tv ρ s n ≤ tv ρ t n := by
  unfold Peanis.Self.FirstOrderTrace.Formula.le
  rw [trSome]
  simp only [trEq]
  change (∃ v : V, tv (Peanis.push v ρ) s (n+1) + tv (Peanis.push v ρ) (fresh n) (n+1) = tv (Peanis.push v ρ) t (n+1)) ↔ _
  simp only [stableVal hs,stableVal ht,freshVal]
  exact addWitnessLE (tv ρ s n) (tv ρ t n)

theorem trLt {n s t} (hs : StableAt n s) (ht : StableAt n t) (ρ : Nat→V) :
    tr ρ (Peanis.Self.FirstOrderTrace.Formula.lt s t) n ↔ tv ρ s n < tv ρ t n := by
  unfold Peanis.Self.FirstOrderTrace.Formula.lt
  rw [trLe (stableSucc hs) ht]; exact succ_le_iff_lt


theorem tvSucc (ρ : Nat→V) (n) (t : T) : tv ρ (succ t) n = tv ρ t n + 1 := rfl
theorem tvPlus (ρ : Nat→V) (n) (t u : T) : tv ρ (plus t u) n = tv ρ t n + tv ρ u n := rfl
theorem tvTimes (ρ : Nat→V) (n) (t u : T) : tv ρ (times t u) n = tv ρ t n * tv ρ u n := rfl

theorem trBeta {n a b i v} (ha : StableAt n a) (hb : StableAt n b) (hi : StableAt n i)
    (hv : StableAt n v) (ρ : Nat→V) : tr ρ (betaGraph a b i v) n ↔
    (tv ρ v n < 1+(tv ρ i n+1)*tv ρ b n ∧ ∃ q : V, tv ρ a n=q*(1+(tv ρ i n+1)*tv ρ b n)+tv ρ v n) := by
  let modulus := succ (times (succ i) b)
  have hm : StableAt n modulus := stableSucc (stableTimes (stableSucc hi) hb)
  change tr ρ (both (Peanis.Self.FirstOrderTrace.Formula.lt v modulus) (someN fun q=>eq a (plus (times q modulus) v))) n ↔ _
  rw [trBoth, trLt hv hm, trSome]
  simp only [trEq,tvPlus,tvTimes,stableVal ha,stableVal hm,stableVal hv,freshVal]
  have m : tv ρ modulus n = 1+(tv ρ i n+1)*tv ρ b n := by
    simp only [modulus,tvSucc,tvTimes,add_comm]
  rw [m]

abbrev envOf {n : Nat} (e : Fin n→V) : Nat→V := rhoOf (modelOps V) (fun _=>none) e Empty.elim

theorem envOf_push {n : Nat} (e : Fin n→V) (x : V) : envOf (x :> e)=Peanis.push x (envOf e) :=
  rhoOf_push (modelOps V) (fun _=>none) e Empty.elim x

theorem bval {n} (e : Fin n→V) (t : T) : (bTerm t n).val e Empty.elim = tv (envOf e) t n := by
  have h := tauTerm_val (modelOps V) 1 (·<·) (fun _=>rfl) (ξ:=Empty) (fun _=>none) e Empty.elim (t n)
  rw [structure_standard] at h
  exact h

def Agree (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (n : Nat) (p : F) (q : BF) : Prop :=
  ∀ e : Fin n→V, (q n).val.Evalb e ↔ tr (envOf e) p n

theorem agEq (n : Nat) (s t : T) : Agree V n (eq s t) (bEq s t) := by
  intro e
  change ((bTerm s n).val e Empty.elim = (bTerm t n).val e Empty.elim) ↔ _
  rw [bval,bval,trEq]

theorem agLt {n s t} (hs : StableAt n s) (ht : StableAt n t) : Agree V n (Peanis.Self.FirstOrderTrace.Formula.lt s t) (bLt s t) := by
  intro e
  change ((bTerm s n).val e Empty.elim < (bTerm t n).val e Empty.elim) ↔ _
  rw [bval,bval,trLt hs ht]

theorem agBoth {n p q bp bq} (hp : Agree V n p bp) (hq : Agree V n q bq) : Agree V n (both p q) (bAnd bp bq) := by
  intro e
  change ((bp n).val.Evalb e ∧ (bq n).val.Evalb e) ↔ _
  rw [hp e,hq e,trBoth]

theorem agEither {n p q bp bq} (hp : Agree V n p bp) (hq : Agree V n q bq) : Agree V n (either p q) (bOr bp bq) := by
  intro e
  change ((bp n).val.Evalb e ∨ (bq n).val.Evalb e) ↔ _
  rw [hp e,hq e,trEither]

theorem agBot (n : Nat) : Agree V n bot bBot := by intro e; exact Iff.rfl

theorem agBeta {n a b i v} (ha : StableAt n a) (hb : StableAt n b) (hi : StableAt n i) (hv : StableAt n v) :
    Agree V n (betaGraph a b i v) (bBeta a b i v) := by
  intro e
  rw [trBeta ha hb hi hv]
  unfold bBeta
  rw [Bounding.HierarchySymbol.Semiformula.val_rew,Semiformula.eval_rew]
  have hbvar : (Semiterm.val e Empty.elim ∘ ⇑(Rew.subst ![bTerm a n,bTerm b n,bTerm i n,bTerm v n]) ∘ Semiterm.bvar) = ![tv (envOf e) a n,tv (envOf e) b n,tv (envOf e) i n,tv (envOf e) v n] := by
    funext j
    obtain ⟨j,hj⟩ := j
    have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> simp [Function.comp_def,bval]
  have hfvar : (Semiterm.val e Empty.elim ∘ ⇑(Rew.subst ![bTerm a n,bTerm b n,bTerm i n,bTerm v n]) ∘ Semiterm.fvar) = (Empty.elim : Empty → V) := by
    funext x; exact x.elim
  rw [hbvar,hfvar]
  exact TraceBoundedSyntax.betaBounded_eval _ _ _ _


theorem agCell {n a b row} (col : Nat) (k : T→F) (bk : T→BF)
    (ha : StableAt n a) (hb : StableAt n b) (hr : StableAt n row)
    (hk : Agree V (n+1) (k (fresh n)) (bk (fresh n))) :
    Agree V n (withCell a b row col k) (bCell a b row col bk) := by
  intro e
  let index := plus (times row (Peanis.Self.FirstOrderTrace.Formula.lit rowWidth)) (Peanis.Self.FirstOrderTrace.Formula.lit col)
  have hi : StableAt n index := stablePlus (stableTimes hr (stableLit _ _)) (stableLit _ _)
  have hbeta : Agree V (n+1) (betaGraph a b index (fresh n)) (bBeta a b index (fresh n)) :=
    agBeta ha.next hb.next hi.next (stableFresh n)
  have hg := agBoth hbeta hk
  change (Semiformula.bexsLT (bTerm (succ a) n) ((bAnd (bBeta a b index (fresh n)) (bk (fresh n))) (n+1)).val).Evalb e ↔
    tr (envOf e) (someN fun v=>both (betaGraph a b index v) (k v)) n
  rw [Semiformula.eval_bexsLT,bval,tvSucc,trSome]
  constructor
  · rintro ⟨x,_,hx⟩
    refine ⟨x,?_⟩
    have h := (hg (x :> e)).mp hx
    rw [envOf_push] at h
    exact h
  · rintro ⟨x,hx⟩
    have hβ := (trBoth _ _ _ _).mp hx |>.1
    have he := (trBeta ha.next hb.next hi.next (stableFresh n) (Peanis.push x (envOf e))).mp hβ
    rw [stableVal ha,stableVal hb,stableVal hi,freshVal] at he
    refine ⟨x,(betaBounds _ _ _ _).mp he |>.1,?_⟩
    apply (hg (x :> e)).mpr
    rw [envOf_push]; exact hx

theorem agEvery {n k} (p : T→F) (bp : T→BF) (hk : StableAt n k)
    (hp : Agree V (n+1) (p (fresh n)) (bp (fresh n))) :
    Agree V n (every fun i => imp (Peanis.Self.FirstOrderTrace.Formula.lt i (succ k)) (p i))
      (bEvery (succ k) bp) := by
  intro e
  change ((Semiformula.ballLT (bTerm (succ k) n) ((bp (fresh n)) (n+1)).val).Evalb e) ↔
    ∀ x : V, tr (Peanis.push x (envOf e)) (Peanis.Self.FirstOrderTrace.Formula.lt (fresh n) (succ k)) (n+1) →
      tr (Peanis.push x (envOf e)) (p (fresh n)) (n+1)
  rw [Semiformula.eval_ballLT,bval,tvSucc]
  constructor
  · intro h x hx
    have he := (trLt (stableFresh n) (stableSucc hk.next) _).mp hx
    rw [freshVal,stableVal (stableSucc hk),tvSucc] at he
    have ht := (hp (x :> e)).mp (h x he)
    rw [envOf_push] at ht; exact ht
  · intro h x hx
    apply (hp (x :> e)).mpr
    rw [envOf_push]
    apply h x
    apply (trLt (stableFresh n) (stableSucc hk.next) _).mpr
    rw [freshVal,stableVal (stableSucc hk),tvSucc]; exact hx


theorem agAtom {n a b row σ} (h : Peanis.Self.Atom)
    (ha : StableAt n a) (hb : StableAt n b) (hr : StableAt n row) :
    Agree V n (withCell a b row 1 fun s => withCell a b row 2 fun v =>
      both (eq s (Peanis.Self.FirstOrderTrace.Formula.lit h.symbol)) (eq v (codeTerm σ h.key)))
      (bCell a b row 1 fun s => bCell a b row 2 fun v =>
      bAnd (bEq s (Peanis.Self.FirstOrderTrace.Formula.lit h.symbol)) (bEq v (codeTerm σ h.key))) := by
  apply agCell 1 _ _ ha hb hr
  apply agCell 2 _ _ ha.next hb.next hr.next
  apply agBoth <;> apply agEq

theorem agClause {n a b row σ} (bi pi : Nat) (c : Peanis.Self.Clause)
    (ha : StableAt n a) (hb : StableAt n b) (hr : StableAt n row) :
    Agree V n (clauseFormula a b row σ bi pi c) (bClause a b row σ bi pi c) := by
  induction c generalizing n row σ bi pi with
  | head h => exact agAtom h ha hb hr
  | bind c ih =>
    apply agCell (bindColumn bi) _ _ ha hb hr
    apply ih (bi+1) pi ha.next hb.next hr.next
  | need h c ih =>
    apply agCell (premColumn pi) _ _ ha hb hr
    apply agBoth
    · exact agLt (stableFresh n) hr.next
    · apply agBoth
      · exact agAtom h ha.next hb.next (stableFresh n)
      · exact ih bi (pi+1) ha.next hb.next hr.next

theorem agChoices {n a b row r} (k : Nat) (cs : List Peanis.Self.Clause)
    (ha : StableAt n a) (hb : StableAt n b) (hr : StableAt n row) :
    Agree V n (ruleChoices a b row r k cs) (bChoices a b row r k cs) := by
  induction cs generalizing k with
  | nil => exact agBot n
  | cons c cs ih =>
    apply agEither
    · exact agBoth (agEq n _ _) (agClause 0 0 c ha hb hr)
    · exact ih (k+1)

theorem agRow {n a b row} (ha : StableAt n a) (hb : StableAt n b) (hr : StableAt n row) :
    Agree V n (rowFormula a b row) (bRow a b row) := by
  apply agCell 0 _ _ ha hb hr
  exact agChoices 0 ruleList ha.next hb.next hr.next

theorem agTrace {n m p d a b k} (ha : StableAt n a) (hb : StableAt n b) (hk : StableAt n k) :
    Agree V n (traceFormula m p d a b k) (bTrace m p d a b k) := by
  apply agBoth
  · apply agEvery _ _ hk
    exact agRow ha.next hb.next (stableFresh n)
  · apply agCell 1 _ _ ha hb hk
    apply agCell 2 _ _ ha.next hb.next hk.next
    apply agBoth <;> apply agEq

theorem stableOpenSlot (i : Nat) : StableAt 6 (fun n => Peanis.Term.var (n-6+i)) := by
  intro j hj
  change Peanis.Term.var (j+1-6+i) = Peanis.Term.var ((j-6+i)+1)
  apply congrArg Peanis.Term.var
  omega

/-- Actual generated six-slot Peanis trace formula and the typed Delta-zero
    Foundation generator agree in every model of PA-minus. This is not
    standard-natural-only reflection or a proof of consistency. -/
theorem traceOpen_agree (e : Fin 6 → V) : bTraceOpen.val.Evalb e ↔ truth (modelOps V) (envOf e) traceOpen := by
  unfold traceOpen bTraceOpen
  exact agTrace (stableOpenSlot 2) (stableOpenSlot 1) (stableOpenSlot 0) e

theorem traceOpen_tau (e : Fin 6 → V) : bTraceOpen.val.Evalb e ↔ (tauForm (fun _=>none) 6 traceOpen).Evalb e := by
  have h := tauForm_eval (modelOps V) 1 (·<·) (fun _=>rfl) (ξ:=Empty) (fun _=>none) e Empty.elim traceOpen
  rw [structure_standard] at h
  exact (traceOpen_agree (V:=V) e).trans h.symm

end PeanisBridge.TraceBoundedAgreement

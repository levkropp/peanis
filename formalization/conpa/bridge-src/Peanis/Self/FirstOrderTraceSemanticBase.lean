import Peanis.Self.FirstOrderTrace

/- M02 SOURCE-ONLY DRAFT. No stock execution yet. The target is the exact
   existing Formula generator from M01, not a replacement formula. -/
namespace Peanis.Self.FirstOrderTrace.SemanticBase
open Peanis.Self.FirstOrderTrace.Formula
set_option genInjectivity false

/-- Extend by chronological binders, preserving the older environment. -/
def extend (ρ : Env) : List Nat → Env
  | [] => ρ
  | x::xs => extend (ρ.withN x) xs

theorem extend_old (ρ : Env) (xs : List Nat) (i : Nat) :
    (extend ρ xs).num (xs.length+i) = ρ.num i := by
  induction xs generalizing ρ i with
  | nil =>
    change ρ.num (0+i) = ρ.num i
    rw [Nat.zero_add]
  | cons x xs ih =>
    change (extend (ρ.withN x) xs).num (xs.length+1+i) = ρ.num i
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact ih (ρ.withN x) (i+1)

/-- Stable value of a generated term under all future binder extensions.
    Including future extensions is essential: agreement only at current
    depth does not justify evaluating the same HOAS term below a binder. -/
def Good (ρ : Env) (n : Nat) (t : T) (v : Nat) : Prop :=
  ∀ xs : List Nat, (t (n+xs.length)).eval (extend ρ xs) = v

theorem Good.here {ρ n t v} (h : Good ρ n t v) : (t n).eval ρ = v :=
  h []

theorem Good.under {ρ n t v} (h : Good ρ n t v) (x : Nat) :
    Good (ρ.withN x) (n+1) t v := by
  intro xs
  exact (congrArg (fun d => (t d).eval (extend (ρ.withN x) xs))
    ((Nat.add_assoc n 1 xs.length).trans (congrArg (n+·) (Nat.add_comm 1 xs.length)))).trans
    (h (x::xs))

/- Arithmetic recursion helpers adapted from Peanlib survey/fin-structural/GraphSupport.lean,
   rechecked here in Peanis, not imported from that library. -/
theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x + z) x).trans ih)

theorem readSub {x y z : Nat} (h : x + z = y) : z = y - x :=
  (undo x z).symm.trans (congrArg (fun a => a - x) h)

theorem addSub {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  let ⟨_,h⟩ := Nat.le.dest h
  (congrArg (fun a => x + a) (readSub h)).symm.trans h

theorem splitFuel (m : Nat) (hm : 0 < m) (fuel n : Nat) (hn : n < fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go, Nat.modCore.go]
    by_cases h : m ≤ n
    · rw [dif_pos h, dif_pos h, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
      exact (congrArg (fun r => m + r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h, dif_neg h]
      exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + Nat.modCore n m = n := by
  change m * Nat.div n m + Nat.modCore n m = n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm, dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n < m) : Nat.modCore n m = n := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm, Nat.modCore.go, dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + n % m = n := by
  have e : n % m = Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m ≤ n.succ then Nat.modCore n.succ m else n.succ) = _
      by_cases h : m ≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m * (n / m) + r) e).trans (splitCore hm n)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) :
    m * a + r < m * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m * a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m)
    (he : m * a + r = m * b + s) : a = b ∧ r = s := by
  have eq : a = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem fresh_good (ρ : Env) (n x : Nat) :
    Good (ρ.withN x) (n+1) (fresh n) x := by
  intro xs
  change (extend (ρ.withN x) xs).num ((n+1+xs.length)-(n+1)) = x
  rw [undo]
  exact extend_old (ρ.withN x) xs 0

private theorem numeral_value (ρ : Env) (i : Nat) : (numeral i).eval ρ = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

theorem goodLit (ρ : Env) (n v : Nat) : Good ρ n (lit v) v :=
  fun _xs => numeral_value _ v

theorem goodZero (ρ : Env) (n : Nat) : Good ρ n Formula.zero 0 :=
  fun _ => rfl

theorem goodSucc {ρ n t v} (h : Good ρ n t v) : Good ρ n (Formula.succ t) v.succ :=
  fun xs => congrArg Nat.succ (h xs)

theorem goodPlus {ρ n s t v w} (hs : Good ρ n s v) (ht : Good ρ n t w) :
    Good ρ n (plus s t) (v+w) :=
  fun xs => congr (congrArg Nat.add (hs xs)) (ht xs)

theorem goodTimes {ρ n s t v w} (hs : Good ρ n s v) (ht : Good ρ n t w) :
    Good ρ n (times s t) (v*w) :=
  fun xs => congr (congrArg Nat.mul (hs xs)) (ht xs)

private theorem indexNat (i : Nat) : index (A:=Nat) i = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

theorem codeTerm_good {ρ n σ τ} (h : ∀ j, Good ρ n (σ j) (τ j)) (c : Code) :
    Good ρ n (codeTerm σ c) (c.eval τ) := by
  induction c with
  | slot i => exact h i
  | lit i => rw [Code.eval, indexNat]; exact goodLit ρ n i
  | inc c ih => exact goodSucc ih
  | pair x y ihx ihy =>
    exact goodPlus (goodTimes (goodPlus ihx ihy) (goodPlus ihx ihy)) ihx

theorem eq_correct {ρ n s t v w} (hs : Good ρ n s v) (ht : Good ρ n t w) :
    Holds ρ (eq s t n) ↔ v = w := by
  change ((s n).eval ρ = (t n).eval ρ) ↔ v = w
  rw [hs.here, ht.here]

/-- Negative conjunction can be decoded because every Holds proposition is
    stable in the exact Peanis model. No excluded middle for arbitrary Props. -/
theorem holds_conj (ρ : Env) (p q : Form) :
    Holds ρ (.conj p q) ↔ Holds ρ p ∧ Holds ρ q := by
  constructor
  · intro h
    exact ⟨stable ρ p (fun np => h (fun hp _ => np hp)),
      stable ρ q (fun nq => h (fun _ hq => nq hq))⟩
  · rintro ⟨hp,hq⟩ reject
    exact reject hp hq

theorem holds_someN_nn (ρ : Env) (n : Nat) (p : T → F) (Q : Nat → Prop)
    (h : ∀ x, Holds (ρ.withN x) (p (fresh n) (n+1)) ↔ Q x) :
    Holds ρ (someN p n) ↔ ¬¬ ∃ x, Q x := by
  constructor
  · intro hx reject
    exact hx (fun x hx => reject ⟨x,(h x).mp hx⟩)
  · intro hx reject
    exact hx (fun ⟨x,hx⟩ => reject x ((h x).mpr hx))

theorem le_correct {ρ n s t v w} (hs : Good ρ n s v) (ht : Good ρ n t w) :
    Holds ρ (Formula.le s t n) ↔ v ≤ w := by
  have e := holds_someN_nn ρ n (fun d => eq (plus s d) t)
    (fun d => v+d=w) (fun d => eq_correct (goodPlus (hs.under d) (fresh_good ρ n d)) (ht.under d))
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => e.mp h (fun ⟨d,hd⟩ => no (Nat.le.intro hd)))
  · intro h
    obtain ⟨d,hd⟩ := Nat.le.dest h
    exact e.mpr (fun reject => reject ⟨d,hd⟩)

theorem lt_correct {ρ n s t v w} (hs : Good ρ n s v) (ht : Good ρ n t w) :
    Holds ρ (Formula.lt s t n) ↔ v < w :=
  le_correct (goodSucc hs) ht

/-- Arithmetic equality and strict bound characterize the actual beta
    remainder, including b=0. All decisions are on concrete Nat. -/
theorem beta_characterization (a b i v : Nat) :
    (v < 1+(i+1)*b ∧ ∃ q, a = q*(1+(i+1)*b)+v) ↔ v = beta a b i := by
  let m := 1+(i+1)*b
  have hm : 0 < m := by
    unfold m
    rw [Nat.add_comm]
    exact Nat.zero_lt_succ _
  constructor
  · rintro ⟨hv,q,hq⟩
    change v = a % m
    have e : m*q+v = m*(a/m)+a%m :=
      ((congrArg (·+v) (Nat.mul_comm m q)).trans hq.symm).trans (splitNat hm a).symm
    exact (splitUnique hv (Nat.mod_lt a hm) e).2
  · intro h
    change v = a % m at h
    rw [h]
    refine ⟨Nat.mod_lt a hm, a/m, ?_⟩
    exact (splitNat hm a).symm.trans (congrArg (·+a%m) (Nat.mul_comm m (a/m)))

theorem betaGraph_correct {ρ n a b i v A B I V}
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hi : Good ρ n i I) (hv : Good ρ n v V) :
    Holds ρ (betaGraph a b i v n) ↔ V = beta A B I := by
  let modulus := Formula.succ (times (Formula.succ i) b)
  let m := 1+(I+1)*B
  have hm : Good ρ n modulus m := by
    have h := goodSucc (goodTimes (goodSucc hi) hb)
    exact fun xs => (h xs).trans (show (I.succ * B).succ = m from Nat.add_comm (I.succ * B) 1)
  have ex := holds_someN_nn ρ n (fun q => eq a (plus (times q modulus) v))
    (fun q => A=q*m+V) (fun q => eq_correct (ha.under q)
      (goodPlus (goodTimes (fresh_good ρ n q) (hm.under q)) (hv.under q)))
  constructor
  · intro h
    obtain ⟨bound,witness⟩ := (holds_conj ρ _ _).mp h
    have vb := (lt_correct hv hm).mp bound
    exact Decidable.byContradiction (fun no =>
      ex.mp witness (fun ⟨q,hq⟩ => no ((beta_characterization A B I V).mp ⟨vb,q,hq⟩)))
  · intro h
    obtain ⟨vb,q,hq⟩ := (beta_characterization A B I V).mpr h
    exact (holds_conj ρ _ _).mpr ⟨(lt_correct hv hm).mpr vb,
      ex.mpr (fun reject => reject ⟨q,hq⟩)⟩

/-- Decode withCell's existential using the unique actual remainder. Q only
    needs stability at the concrete chosen value, which the later finite
    Boolean checker supplies. -/
theorem withCell_correct {ρ n a b row A B R} (col : Nat) (k : T → F) (Q : Nat → Prop)
    (ha : Good ρ n a A) (hb : Good ρ n b B) (hr : Good ρ n row R)
    (h : ∀ v, Holds (ρ.withN v) (k (fresh n) (n+1)) ↔ Q v)
    (stableQ : (¬¬Q (cell A B R col)) → Q (cell A B R col)) :
    Holds ρ (withCell a b row col k n) ↔ Q (cell A B R col) := by
  have ex := holds_someN_nn ρ n
    (fun v => both (betaGraph a b (plus (times row (lit rowWidth)) (lit col)) v) (k v))
    (fun v => v = cell A B R col ∧ Q v) (fun v => by
      have e := betaGraph_correct (ha.under v) (hb.under v)
        (goodPlus (goodTimes (hr.under v) (goodLit _ _ rowWidth)) (goodLit _ _ col))
        (fresh_good ρ n v)
      exact (holds_conj _ _ _).trans (and_congr e (h v)))
  constructor
  · intro w
    apply stableQ
    intro bad
    exact ex.mp w (fun ⟨v,e,hv⟩ => bad (e ▸ hv))
  · intro w
    exact ex.mpr (fun reject => reject ⟨cell A B R col,rfl,w⟩)

end Peanis.Self.FirstOrderTrace.SemanticBase

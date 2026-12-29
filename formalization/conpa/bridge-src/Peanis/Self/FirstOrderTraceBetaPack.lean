import Peanis.Self.FirstOrderTraceCRT

namespace Peanis.Self.FirstOrderTrace.CRT

open SemanticBase

def modulus (b i : Nat) : Nat := 1+(i+1)*b
def DivRange (b N : Nat) : Prop := ∀ d, 0<d → d<N → ∃t, b=d*t

theorem subPositive {x y : Nat} (h : x<y) : 0<y-x := by
  apply Nat.lt_of_le_of_ne (Nat.zero_le _)
  intro e
  have g := addSub (Nat.le_of_lt h)
  rw [← e,Nat.add_zero] at g
  exact Nat.not_lt_of_ge (Nat.le_of_eq g.symm) h

theorem pairInverse {b N i j : Nat} (hb : DivRange b N) (hi : i<N) (hj : j<N) (hne : i≠j) :
    ∃v, Cong (modulus b i) (modulus b j*v) 1 := by
  by_cases h : i<j
  · let d := j-i
    have hd : 0<d := subPositive h
    have hN : d<N := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
    obtain ⟨t,ht⟩ := hb d hd hN
    refine ⟨(i+1)*(i+1)*t,?_⟩
    have e : i+1+d=j+1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 d, ←Nat.add_assoc, addSub (Nat.le_of_lt h)]
    have z := positivePair ht (i+1)
    rw [e] at z
    exact z
  · have hji : j<i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun e=>hne e.symm)
    let d := i-j
    have hd : 0<d := subPositive hji
    obtain ⟨t,ht⟩ := hb d hd (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)
    refine ⟨((i+1)*b)*((i+1)*(i+1)*t),?_⟩
    have eq1 : d+(j+1)=i+1 := by
      rw [← Nat.add_assoc, Nat.add_comm d j, addSub (Nat.le_of_lt hji)]
    have e : (i+1)-d=j+1 := (readSub eq1).symm
    have z := negativePair ht (Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ i))
    rw [e] at z
    exact z

theorem selectorPrefix {b N i : Nat} (hi : i<N) (hb : DivRange b N) (k : Nat) (hk : k≤N) :
    ∃u, Cong (modulus b i) u 1 ∧ ∀ j, j<k → j≠i → Cong (modulus b j) u 0 := by
  induction k with
  | zero => exact ⟨1,congRefl _ _,fun j hj _=>False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
    obtain ⟨u,hu,hu0⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
    by_cases he : k=i
    · refine ⟨u,hu,?_⟩
      intro j hj hji
      exact hu0 j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun e=>hji (e.trans he))) hji
    · obtain ⟨v,hv⟩ := pairInverse hb hi (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) (fun e=>he e.symm)
      refine ⟨u*(modulus b k*v),congMul hu hv,?_⟩
      intro j hj hji
      by_cases ej : j=k
      · subst j
        rw [Nat.mul_comm u]
        have hz := congScale (congZero (modulus b k) v) u
        rw [Nat.zero_mul] at hz
        exact hz
      · have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) ej
        have hz := congScale (hu0 j hlt hji) (modulus b k*v)
        rw [Nat.zero_mul] at hz
        exact hz

theorem selector {b N i : Nat} (hi : i<N) (hb : DivRange b N) :
    ∃u, Cong (modulus b i) u 1 ∧ ∀ j, j<N → j≠i → Cong (modulus b j) u 0 :=
  selectorPrefix hi hb N (Nat.le_refl N)

theorem partialSum {b N : Nat} (hb : DivRange b N) (cell : Nat→Nat) (k : Nat) (hk : k≤N) :
    ∃a, ∀ j, j<N → Cong (modulus b j) a (if j<k then cell j else 0) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    intro j hj
    rw [if_neg (Nat.not_lt_zero _)]
    exact congRefl _ _
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
    obtain ⟨u,hu,hu0⟩ := selector (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) hb
    refine ⟨a+u*cell k,?_⟩
    intro j hj
    by_cases e : j=k
    · subst j
      have h0 := ha k hj
      rw [if_neg (Nat.lt_irrefl k)] at h0
      rw [if_pos (Nat.lt_succ_self k)]
      have z := congAdd h0 (congScale hu (cell k))
      rw [Nat.one_mul,Nat.zero_add] at z
      exact z
    · have z := congAdd (ha j hj) (congScale (hu0 j hj e) (cell k))
      rw [Nat.zero_mul,Nat.add_zero] at z
      by_cases h : j<k
      · rw [if_pos h] at z
        rw [if_pos (Nat.lt_trans h (Nat.lt_succ_self k))]
        exact z
      · rw [if_neg h] at z
        rw [if_neg (fun h' => h (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h') e))]
        exact z

theorem betaPackWith {b N : Nat} (hb : DivRange b N) (cell : Nat→Nat)
    (small : ∀i, i<N → cell i < modulus b i) :
    ∃a, ∀i, i<N → beta a b i=cell i := by
  obtain ⟨a,ha⟩ := partialSum hb cell N (Nat.le_refl N)
  refine ⟨a,?_⟩
  intro i hi
  have h := ha i hi
  rw [if_pos hi] at h
  exact congRem (small i hi) h

/-- A constructive common positive multiple of the integers 1,...,N. -/
theorem rangeMultiple (N : Nat) : ∃b, 0<b ∧ DivRange b (N+1) := by
  induction N with
  | zero =>
    refine ⟨1,Nat.zero_lt_succ _,?_⟩
    intro d hd hn
    exact False.elim (Nat.not_lt_of_ge hd hn)
  | succ N ih =>
    obtain ⟨b,hb,hdiv⟩ := ih
    refine ⟨b*(N+1),Nat.mul_pos hb (Nat.zero_lt_succ _),?_⟩
    intro d hd hlo
    have hle := Nat.le_of_lt_succ hlo
    by_cases e : d=N+1
    · subst d
      exact ⟨b,Nat.mul_comm _ _⟩
    · obtain ⟨t,eq⟩ := hdiv d hd (Nat.lt_of_le_of_ne hle e)
      exact ⟨t*(N+1),by rw [← mulAssoc,←eq]⟩

theorem finiteBound (cell : Nat→Nat) (N : Nat) : ∃B, 0<B ∧ ∀i, i<N → cell i<B := by
  induction N with
  | zero => exact ⟨1,Nat.zero_lt_succ _,fun i hi=>False.elim (Nat.not_lt_zero _ hi)⟩
  | succ N ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B+cell N+1,Nat.zero_lt_succ _,?_⟩
    intro i hi
    by_cases e : i=N
    · subst i
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_succ_self _)
    · exact Nat.lt_of_lt_of_le (h i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))

/-- Every finite initial segment of an arbitrary natural sequence is represented
    by a common pair of beta parameters. No choice or CRT axiom is used. -/
theorem betaPack (cell : Nat→Nat) (N : Nat) :
    ∃a b, ∀ i, i<N → beta a b i=cell i := by
  obtain ⟨f,hf,hdiv⟩ := rangeMultiple N
  obtain ⟨B,hB,hbound⟩ := finiteBound cell N
  let b := f*B
  have hBleb : B≤b := by
    exact (Nat.one_mul B) ▸ Nat.mul_le_mul_right B hf
  have hd : DivRange b N := by
    intro d h0 hN
    obtain ⟨t,ht⟩ := hdiv d h0 (Nat.lt_trans hN (Nat.lt_succ_self N))
    exact ⟨t*B,by unfold b; rw [←mulAssoc,←ht]⟩
  have small : ∀ i, i<N → cell i < modulus b i := by
    intro i hi
    have hbm : b≤(i+1)*b := by
      have h := Nat.mul_le_mul_right b (Nat.zero_lt_succ i)
      rw [Nat.one_mul] at h
      exact h
    have hm : (i+1)*b < modulus b i := by
      unfold modulus
      rw [Nat.add_comm 1]
      exact Nat.lt_succ_self _
    exact Nat.lt_trans (Nat.lt_of_lt_of_le (hbound i hi) (Nat.le_trans hBleb hbm)) hm
  obtain ⟨a,ha⟩ := betaPackWith hd cell small
  exact ⟨a,b,ha⟩

end Peanis.Self.FirstOrderTrace.CRT

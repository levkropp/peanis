import PeanisBridge.TraceModelRelation
import Foundation.FirstOrder.Arithmetic.Induction.Basic

namespace PeanisBridge.TraceModelCRT
set_option linter.unusedSectionVars false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- Additive witness congruence in arbitrary weak arithmetic models. -/
def Cong (m x y : V) : Prop := ∃ u v : V, x + m*u = y + m*v

theorem congRefl (m x : V) : Cong m x x := ⟨0,0,rfl⟩
theorem congSymm {m x y : V} (h : Cong m x y) : Cong m y x := by
  obtain ⟨u,v,h⟩ := h; exact ⟨v,u,h.symm⟩
theorem congTrans {m x y z : V} (h : Cong m x y) (k : Cong m y z) : Cong m x z := by
  obtain ⟨u,v,e⟩ := h; obtain ⟨s,t,f⟩ := k
  refine ⟨u+s,v+t,?_⟩
  calc
    x + m*(u+s) = (x+m*u)+m*s := by rw [mul_add,add_assoc]
    _ = (y+m*v)+m*s := by rw [e]
    _ = (y+m*s)+m*v := by ac_rfl
    _ = (z+m*t)+m*v := by rw [f]
    _ = z + m*(v+t) := by rw [mul_add]; ac_rfl

theorem congAdd {m x y z w : V} (h : Cong m x y) (k : Cong m z w) : Cong m (x+z) (y+w) := by
  obtain ⟨u,v,e⟩ := h; obtain ⟨s,t,f⟩ := k
  refine ⟨u+s,v+t,?_⟩
  calc
    x+z+m*(u+s) = (x+m*u)+(z+m*s) := by rw [mul_add]; ac_rfl
    _ = (y+m*v)+(w+m*t) := by rw [e,f]
    _ = y+w+m*(v+t) := by rw [mul_add]; ac_rfl

theorem congScale {m x y : V} (h : Cong m x y) (k : V) : Cong m (x*k) (y*k) := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨u*k,v*k,?_⟩
  calc
    x*k+m*(u*k) = (x+m*u)*k := by rw [add_mul,mul_assoc]
    _ = (y+m*v)*k := by rw [e]
    _ = y*k+m*(v*k) := by rw [add_mul,mul_assoc]

theorem congMul {m x y z w : V} (h : Cong m x y) (k : Cong m z w) : Cong m (x*z) (y*w) := by
  apply congTrans (congScale h z)
  rw [mul_comm y z,mul_comm y w]
  exact congScale k y

theorem congOffset (m x k : V) : Cong m (x+m*k) x := ⟨0,k,by simp⟩
theorem congZero (m k : V) : Cong m (m*k) 0 := ⟨0,k,by simp⟩

theorem squareInverse (c b : V) : Cong (1+c*b) (c*b*(c*b)) 1 := by
  refine ⟨2,1+c*b,?_⟩
  rw [← one_add_one_eq_two]
  simp only [mul_add,add_mul,mul_one,one_mul]
  ac_rfl

theorem diffInverse {b d t : V} (h : b=d*t) (c : V) : Cong (1+c*b) ((c*c*t)*(d*b)) 1 := by
  have e : (c*c*t)*(d*b) = c*b*(c*b) := by rw [h]; ac_rfl
  rw [e]; exact squareInverse c b

theorem positivePair {b d t : V} (h : b=d*t) (c : V) :
    Cong (1+c*b) ((1+(c+d)*b)*(c*c*t)) 1 := by
  have e : 1+(c+d)*b = d*b+(1+c*b)*1  := by rw [add_mul,mul_one]; ac_rfl
  rw [e]
  exact congTrans (congScale (congOffset _ _ _) _) (by rw [mul_comm (d*b)]; exact diffInverse h c)

theorem negViaPred {x y z : V} (h : x+y=1+z) : Cong (1+z) (x*z) y := by
  refine ⟨1,x,?_⟩
  calc
    x*z+(1+z)*1 = x*z+(x+y) := by rw [mul_one,←h]
    _ = y+(1+z)*x := by rw [add_mul,one_mul]; ac_rfl

theorem negativePair {b d t c c' : V} (h : b=d*t) (hc : c=c'+d) :
    Cong (1+c*b) ((1+c'*b)*((c*b)*(c*c*t))) 1 := by
  have e : (1+c'*b)+d*b=1+c*b := by rw [hc,add_mul]; ac_rfl
  have k := congScale (negViaPred e) (c*c*t)
  rw [mul_assoc] at k
  exact congTrans k (by rw [mul_comm (d*b)]; exact diffInverse h c)


def modulus (b i : V) : V := 1+(i+1)*b
def DivRange (b N : V) : Prop := ∀ d, 0<d → d<N → ∃ t, b=d*t

/-- The explicit inverse for distinct beta moduli requires only arithmetic
    and a divisible range, not an external CRT or standardness. -/
theorem pairInverse {b N i j : V} (hb : DivRange b N) (hi : i<N) (hj : j<N) (hne : i≠j) :
    ∃v, Cong (modulus b i) (modulus b j*v) 1 := by
  rcases lt_trichotomy i j with hij|hij|hji
  · obtain ⟨d,hd,he⟩ := lt_iff_exists_add.mp hij
    have hN : d<N := lt_of_le_of_lt (by rw [he]; exact le_add_self) hj
    obtain ⟨t,ht⟩ := hb d hd hN
    refine ⟨(i+1)*(i+1)*t,?_⟩
    have e : i+1+d=j+1 := by rw [he]; ac_rfl
    have h := positivePair ht (i+1)
    rw [e] at h
    exact h
  · exact False.elim (hne hij)
  · obtain ⟨d,hd,he⟩ := lt_iff_exists_add.mp hji
    have hN : d<N := lt_of_le_of_lt (by rw [he]; exact le_add_self) hi
    obtain ⟨t,ht⟩ := hb d hd hN
    refine ⟨((i+1)*b)*((i+1)*(i+1)*t),?_⟩
    have e : i+1=(j+1)+d := by rw [he]; ac_rfl
    exact negativePair ht e

/-- A small congruent residue has the exact additive quotient witness,
    with no division algorithm assumption and no standard-natural decoding. -/
theorem congrRemainder {m x r : V} (hr : r<m) (h : Cong m x r) : ∃ q : V, x=q*m+r := by
  obtain ⟨u,v,e⟩ := h
  by_cases huv : u≤v
  · obtain ⟨q,rfl⟩ := le_iff_exists_add.mp huv
    refine ⟨q,?_⟩
    rw [mul_add] at e
    apply add_right_cancel (b:=m*u)
    calc
      x+m*u = r+(m*u+m*q) := e
      _ = q*m+r+m*u := by ac_rfl
  · have huv' : v<u := lt_of_not_ge huv
    obtain ⟨q,hq,rfl⟩ := lt_iff_exists_add.mp huv'
    rw [mul_add] at e
    have er : x+m*q=r := by
      apply add_right_cancel (b:=m*v)
      calc
        x+m*q+m*v = x+(m*v+m*q) := by ac_rfl
        _ = r+m*v := e
    have hmq : m ≤ m*q := by
      have h := Arithmetic.mul_le_mul_left (a:=m) (one_le_of_zero_lt q hq)
      simpa using h
    have hmr : m≤r := by rw [←er]; exact le_trans hmq le_add_self
    exact False.elim (not_lt_of_ge hmr hr)


section WeakInduction
variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- DivRange itself has a bounded witness presentation. -/
theorem divRangeBound (b N : V) : DivRange b N ↔ ∀ d < N, 0<d → ∃ t < b+1, b=d*t := by
  constructor
  · intro h d hd h0
    obtain ⟨t,ht⟩:=h d h0 hd
    have ht' : t ≤ b := by rw [ht]; simpa using Arithmetic.mul_le_mul_right (a:=t) (one_le_of_zero_lt d h0)
    exact ⟨t,le_iff_lt_succ.mp ht',ht⟩
  · intro h d hd hN
    obtain ⟨t,_,eq⟩ := h d hN hd
    exact ⟨t,eq⟩

def divRangeFormula : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “b N. ∀ d < N, 0<d → ∃ t < b+1, b=d*t”

instance divRangeDefined : 𝚺ᴬ₀-Relation[V] DivRange via divRangeFormula := .mk fun v => by
  change divRangeFormula.val.Evalb v ↔ DivRange (v 0) (v 1)
  rw [divRangeBound]
  simp [divRangeFormula]

instance divRangeDefinable : 𝚺ᴬ₀-Relation[V] DivRange := divRangeDefined.to_definable

/-- The range multiple is constructed by actual model-internal Sigma-one
    induction, so it also covers nonstandard finite lengths. -/
theorem rangeMultiple (N : V) : ∃ b, 0<b ∧ DivRange b (N+1) := by
  induction N using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    refine ⟨1,Arithmetic.zero_lt_one,?_⟩
    intro d hd hn
    exact False.elim ((not_lt_of_ge (one_le_of_zero_lt d hd)) (by simpa using hn))
  | succ N ih =>
    obtain ⟨b,hb,hdiv⟩:=ih
    refine ⟨b*(N+1),mul_pos hb (by simp),?_⟩
    intro d hd hlo
    have hle : d≤N+1 := le_iff_lt_succ.mpr hlo
    by_cases e : d=N+1
    · subst d
      exact ⟨b,mul_comm _ _⟩
    · obtain ⟨t,eq⟩:=hdiv d hd (lt_of_le_of_ne hle e)
      exact ⟨t*(N+1),by rw [←mul_assoc,←eq]⟩


def congFormula : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “m x y. ∃ u v, x+m*u=y+m*v”
instance congDefined : 𝚺ᴬ₁-Relation₃[V] Cong via congFormula := .mk fun v=>by simp [congFormula,Cong]
instance congDefinable : 𝚺ᴬ₁-Relation₃[V] Cong := congDefined.to_definable

def modulusFormula : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “y b i. y=1+(i+1)*b”
instance modulusDefined : 𝚺ᴬ₀-Function₂[V] modulus via modulusFormula := .mk fun v=>by simp [modulusFormula,modulus]
instance modulusDefinable : 𝚺ᴬ₀-Function₂[V] modulus := modulusDefined.to_definable

theorem selectorPrefix {b N i : V} (hi : i<N) (hb : DivRange b N) (k : V) :
    ∃ u, Cong (modulus b i) u 1 ∧ ∀ j < k, j<N → j≠i → Cong (modulus b j) u 0 := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => exact ⟨1,congRefl _ _,fun j hj _ _=>False.elim (not_lt_of_ge (Arithmetic.zero_le j) hj)⟩
  | succ k ih =>
    obtain ⟨u,hu,hu0⟩:=ih
    by_cases useful : k<N ∧ k≠i
    · obtain ⟨v,hv⟩:=pairInverse hb hi useful.1 useful.2.symm
      refine ⟨u*(modulus b k*v),by simpa using congMul hu hv,?_⟩
      intro j hj hjN hji
      by_cases ej : j=k
      · subst j
        rw [mul_comm u]
        have hz := congScale (congZero (modulus b k) v) u
        rw [zero_mul] at hz
        exact hz
      · have hlt := lt_of_le_of_ne (le_iff_lt_succ.mpr hj) ej
        have hz := congScale (hu0 j hlt hjN hji) (modulus b k*v)
        rw [zero_mul] at hz
        exact hz
    · refine ⟨u,hu,?_⟩
      intro j hj hjN hji
      have ej : j≠k := by intro e; subst j; exact useful ⟨hjN,hji⟩
      exact hu0 j (lt_of_le_of_ne (le_iff_lt_succ.mpr hj) ej) hjN hji

theorem selector {b N i : V} (hi : i<N) (hb : DivRange b N) :
    ∃u, Cong (modulus b i) u 1 ∧ ∀ j < N, j≠i → Cong (modulus b j) u 0 := by
  obtain ⟨u,hu,h⟩:=selectorPrefix hi hb N
  exact ⟨u,hu,fun j hj hji=>h j hj hj hji⟩


/-- Invariant for summing selectors over the internal bounded interval.
    The cell function is explicitly Sigma-one definable; arbitrary external
    functions on nonstandard V are not asserted packable. -/
theorem partialSum {b N : V} (hb : DivRange b N) (cell : V→V) (hc : 𝚺ᴬ₁-Function₁ cell) (k : V) :
    ∃ a, (∀ j < N, j<k → Cong (modulus b j) a (cell j)) ∧ (∀ j < N, k≤j → Cong (modulus b j) a 0) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => exact ⟨0,fun j _ hj=>False.elim (not_lt_of_ge (Arithmetic.zero_le j) hj),fun j _ _=>congRefl _ _⟩
  | succ k ih =>
    obtain ⟨a,ha,h0⟩:=ih
    by_cases hk : k<N
    · obtain ⟨u,hu,hu0⟩:=selector hk hb
      refine ⟨a+u*cell k,?_,?_⟩
      · intro j hj hjk
        by_cases e : j=k
        · subst j
          have z := congAdd (h0 k hj (le_refl k)) (congScale hu (cell k))
          simpa using z
        · have hlt := lt_of_le_of_ne (le_iff_lt_succ.mpr hjk) e
          have z := congAdd (ha j hj hlt) (congScale (hu0 j hj e) (cell k))
          simpa using z
      · intro j hj hjk
        have e : j≠k := by
          intro e; subst j; exact not_lt_of_ge hjk (by simpa [add_comm] using (lt_add_one k))
        have hle : k≤j := (le_of_lt (lt_add_one k)).trans hjk
        have z := congAdd (h0 j hj hle) (congScale (hu0 j hj e) (cell k))
        simpa using z
    · refine ⟨a,?_,?_⟩
      · intro j hj _; exact ha j hj (lt_of_lt_of_le hj (le_of_not_gt hk))
      · intro j hj hjk
        exact False.elim (not_lt_of_ge ((le_of_not_gt hk).trans ((le_of_lt (lt_add_one k)).trans hjk)) hj)

theorem betaPackWith {b N : V} (hb : DivRange b N) (cell : V→V) (hc : 𝚺ᴬ₁-Function₁ cell)
    (small : ∀ i < N, cell i < modulus b i) : ∃ a, ∀ i < N, PeanisBridge.TraceModelRelation.betaRel a b i (cell i) := by
  obtain ⟨a,ha,_⟩ := partialSum hb cell hc N
  refine ⟨a,fun i hi=>⟨small i hi,?_⟩⟩
  exact congrRemainder (small i hi) (ha i hi hi)

theorem finiteBound (cell : V→V) (hc : 𝚺ᴬ₁-Function₁ cell) (N : V) : ∃ B, 0<B ∧ ∀ i < N, cell i<B := by
  induction N using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => exact ⟨1,Arithmetic.zero_lt_one,fun i hi=>False.elim (not_lt_of_ge (Arithmetic.zero_le i) hi)⟩
  | succ N ih =>
    obtain ⟨B,hB,h⟩:=ih
    refine ⟨B+cell N+1,by simp,?_⟩
    intro i hi
    by_cases e : i=N
    · subst i
      exact lt_of_le_of_lt le_add_self (lt_add_one _)
    · exact lt_of_lt_of_le (h i (lt_of_le_of_ne (le_iff_lt_succ.mpr hi) e)) (le_self_add.trans (le_of_lt (lt_add_one _)))

/-- Every internally finite Sigma-one definable sequence can be packed into
    the actual Peanis beta graph in an arbitrary IΣ₁ model. -/
theorem betaPack (cell : V→V) (hc : 𝚺ᴬ₁-Function₁ cell) (N : V) :
    ∃ a b, ∀ i < N, PeanisBridge.TraceModelRelation.betaRel a b i (cell i) := by
  obtain ⟨f,hf,hdiv⟩:=rangeMultiple N
  obtain ⟨B,hB,hbound⟩:=finiteBound cell hc N
  let b := f*B
  have hBleb : B≤b := by
    have h := Arithmetic.mul_le_mul_right (a:=B) (one_le_of_zero_lt f hf)
    simpa [b] using h
  have hd : DivRange b N := by
    intro d h0 hN
    obtain ⟨t,ht⟩:=hdiv d h0 (lt_trans hN (lt_add_one _))
    exact ⟨t*B,by unfold b; rw [←mul_assoc,←ht]⟩
  have small : ∀ i < N, cell i < modulus b i := by
    intro i hi
    have hbm : b≤(i+1)*b := by
      have h := Arithmetic.mul_le_mul_right (a:=b) (one_le_of_zero_lt (i+1) (by simp))
      simpa using h
    have hm : (i+1)*b < modulus b i := by unfold modulus; rw [add_comm 1]; exact lt_add_one _
    exact lt_trans (lt_of_lt_of_le (hbound i hi) (hBleb.trans hbm)) hm
  obtain ⟨a,ha⟩:=betaPackWith hd cell hc small
  exact ⟨a,b,ha⟩

end WeakInduction
end PeanisBridge.TraceModelCRT

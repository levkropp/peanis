import Peanis.Self.FirstOrderTraceSemanticBase

namespace Peanis.Self.FirstOrderTrace.CRT

open SemanticBase

theorem addMul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem mulAssoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rw [Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ, Nat.mul_add,ih]

theorem mulLeftComm (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [← mulAssoc,Nat.mul_comm a b,mulAssoc]


theorem addSwap (a b c : Nat) : a+b+c=a+c+b := by
  rw [Nat.add_assoc,Nat.add_comm b c,← Nat.add_assoc]

theorem addInterchange (a b c d : Nat) : a+b+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b (c+d),Nat.add_left_comm b c d,← Nat.add_assoc]

/-- Natural additive witness congruence, including modulus zero. -/
def Cong (m x y : Nat) : Prop := ∃ u v : Nat, x + m*u = y + m*v

theorem congRefl (m x : Nat) : Cong m x x := ⟨0,0,rfl⟩
theorem congSymm {m x y : Nat} (h : Cong m x y) : Cong m y x :=
  let ⟨u,v,e⟩ := h
  ⟨v,u,e.symm⟩

theorem congTrans {m x y z : Nat} (h : Cong m x y) (k : Cong m y z) : Cong m x z := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨s,t,f⟩ := k
  refine ⟨u+s,v+t,?_⟩
  rw [Nat.mul_add,Nat.mul_add]
  calc
    x + (m*u + m*s) = (x+m*u)+m*s := (Nat.add_assoc _ _ _).symm
    _ = (y+m*v)+m*s := congrArg (·+m*s) e
    _ = (y+m*s)+m*v := addSwap _ _ _
    _ = (z+m*t)+m*v := congrArg (·+m*v) f
    _ = z + (m*v+m*t) := by rw [Nat.add_assoc,Nat.add_comm (m*t) (m*v)]

theorem congAdd {m x y z w : Nat} (h : Cong m x y) (k : Cong m z w) :
    Cong m (x+z) (y+w) := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨s,t,f⟩ := k
  refine ⟨u+s,v+t,?_⟩
  rw [Nat.mul_add,Nat.mul_add]
  calc
    x+z+(m*u+m*s) = (x+m*u)+(z+m*s) := addInterchange _ _ _ _
    _ = (y+m*v)+(w+m*t) := (congrArg (·+(z+m*s)) e).trans (congrArg ((y+m*v)+·) f)
    _ = y+w+(m*v+m*t) := addInterchange _ _ _ _

theorem congScale {m x y : Nat} (h : Cong m x y) (k : Nat) :
    Cong m (x*k) (y*k) := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨u*k,v*k,?_⟩
  calc
    x*k+m*(u*k) = (x+m*u)*k := by rw [addMul,mulAssoc]
    _ = (y+m*v)*k := congrArg (·*k) e
    _ = y*k+m*(v*k) := by rw [addMul,mulAssoc]

theorem congMul {m x y z w : Nat} (h : Cong m x y) (k : Cong m z w) :
    Cong m (x*z) (y*w) := by
  apply congTrans (congScale h z)
  rw [Nat.mul_comm y z,Nat.mul_comm y w]
  exact congScale k y

theorem congOffset (m x k : Nat) : Cong m (x+m*k) x :=
  ⟨0,k,by rw [Nat.mul_zero,Nat.add_zero]⟩

theorem congZero (m k : Nat) : Cong m (m*k) 0 := by
  exact (Nat.zero_add (m*k)) ▸ congOffset m 0 k

theorem congRem {m x v : Nat} (hv : v < m) (h : Cong m x v) : x%m = v := by
  obtain ⟨u,w,e⟩ := h
  have hm := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have e' : m*(x/m+u)+x%m = m*w+v := by
    rw [Nat.mul_add]
    calc
      m*(x/m)+m*u+x%m = (m*(x/m)+x%m)+m*u := addSwap _ _ _
      _ = x+m*u := congrArg (·+m*u) (splitNat hm x)
      _ = v+m*w := e
      _ = m*w+v := Nat.add_comm _ _
  exact (splitUnique (Nat.mod_lt x hm) hv e').2

theorem squareInverse (c b : Nat) : Cong (1+c*b) (c*b*(c*b)) 1 := by
  refine ⟨2,1+c*b,?_⟩
  let z := c*b
  change z*z+(1+z)*2=1+(1+z)*(1+z)
  rw [Nat.mul_succ,Nat.mul_one,Nat.mul_add,Nat.mul_one,addMul,Nat.one_mul]
  calc
    z*z+(1+z+(1+z)) = (1+z+(1+z))+z*z := Nat.add_comm _ _
    _ = ((1+1)+(z+z))+z*z := congrArg (·+z*z) (addInterchange 1 z 1 z)
    _ = 1+(1+z+(z+z*z)) := by
      rw [Nat.add_assoc (1+1) (z+z), Nat.add_assoc 1 1, Nat.add_assoc z z, ← Nat.add_assoc 1 z]


theorem diffInverse {b d t : Nat} (h : b=d*t) (c : Nat) :
    Cong (1+c*b) ((c*c*t)*(d*b)) 1 := by
  have e : (c*c*t)*(d*b) = c*b*(c*b) := by
    calc
      (c*c*t)*(d*b) = c*c*(d*t)*b := by rw [mulAssoc (c*c) t (d*b), ← mulAssoc t d b, Nat.mul_comm t d, ← mulAssoc]
      _ = c*b*(c*b) := by
        rw [← h,mulAssoc c c b,mulAssoc c (c*b) b,mulAssoc c b (c*b)]
        exact congrArg (c*·) (Nat.mul_comm (c*b) b)
  rw [e]
  exact squareInverse c b

theorem positivePair {b d t : Nat} (h : b=d*t) (c : Nat) :
    Cong (1+c*b) ((1+(c+d)*b)*(c*c*t)) 1 := by
  have e : 1+(c+d)*b = d*b+(1+c*b)*1 := by
    rw [addMul,Nat.mul_one]
    rw [← Nat.add_assoc, Nat.add_comm (1+c*b) (d*b)]
  rw [e]
  exact congTrans (congScale (congOffset _ _ _) _) (by
    rw [Nat.mul_comm (d*b)]
    exact diffInverse h c)

/-- Negating a residue is multiplication by the predecessor of its modulus. -/
theorem negViaPred {x y z : Nat} (h : x+y=1+z) :
    Cong (1+z) (x*z) y := by
  refine ⟨1,x,?_⟩
  rw [Nat.mul_one,addMul,Nat.one_mul,← h]
  rw [Nat.mul_comm z x, Nat.add_comm (x*z) (x+y),Nat.add_assoc x y, Nat.add_left_comm x y]

theorem negativePair {b d t c : Nat} (h : b=d*t) (hd : d≤c) :
    Cong (1+c*b) ((1+(c-d)*b)*((c*b)*(c*c*t))) 1 := by
  have e : (1+(c-d)*b)+d*b=1+c*b := by
    rw [Nat.add_assoc,← addMul,Nat.add_comm (c-d) d,addSub hd]
  have k := congScale (negViaPred e) (c*c*t)
  rw [mulAssoc] at k
  exact congTrans k (by rw [Nat.mul_comm (d*b)]; exact diffInverse h c)

end Peanis.Self.FirstOrderTrace.CRT

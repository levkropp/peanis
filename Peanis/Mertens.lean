import Peanis.Syntax

/- A proposed arithmetic target. The two theorems below concern syntax only.
   The relation between this formula, the Mertens bound and RH remains open
   in Peanis. Named binders compile to ordinary first-order terms. -/
namespace Peanis.Mertens

abbrev T := Nat → Term
abbrev F := Nat → Form

private def zero : T := fun _ => .zero
private def succ (a : T) : T := fun n => .succ (a n)
private def one := succ zero
private def two := succ one
private def plus (a b : T) : T := fun n => .add (a n) (b n)
private def times (a b : T) : T := fun n => .mul (a n) (b n)
private def eq (a b : T) : F := fun n => .eq (a n) (b n)
private def both (p q : F) : F := fun n => .conj (p n) (q n)
private def implies (p q : F) : F := fun n => .imp (p n) (q n)
private def neg (p : F) : F := fun n => .neg (p n)
private def either (p q : F) : F := implies (neg p) q
private def fresh (depth : Nat) : T := fun n => .var (n - (depth+1))
private def someN (p : T → F) : F := fun n => .exN (p (fresh n) (n+1))
private def every (p : T → F) : F := fun n => .allN (p (fresh n) (n+1))
private def le (a b : T) := someN fun d => eq (plus a d) b
private def lt (a b : T) := le (succ a) b
private def divides (a b : T) := someN fun d => eq (times a d) b
private def prime (p : T) := both (lt one p) (every fun a =>
  implies (divides a p) (either (eq a one) (eq a p)))

/-- Gödel beta. Sequence i is the remainder of a modulo 1 + (i+1)b. -/
private def entry (a b i value : T) : F :=
  let modulus := succ (times (succ i) b)
  both (lt value modulus) (someN fun q => eq a (plus (times q modulus) value))

private def sequence (body : (T → T → F) → F) : F :=
  someN fun a => someN fun b => body (entry a b)

private def power (x k y : T) : F :=
  sequence fun u => both (u zero one) (both (u k y)
    (every fun i => implies (lt i k) (someN fun z =>
      both (u i z) (u (succ i) (times z x)))))

/-- u(i) encodes μ(i)+1. Strip a prime p from i=pj. A second copy
    forces μ(i)=0, otherwise the sign flips. Only indices 1 through n matter. -/
private def mobius (n : T) (u : T → T → F) : F :=
  both (u one two) (every fun i =>
    implies (both (lt one i) (le i n)) (someN fun p => someN fun j =>
      both (both (prime p) (eq (times p j) i))
        (both (implies (divides p j) (u i one))
          (implies (neg (divides p j)) (someN fun x => someN fun y =>
            both (both (u i x) (u j y)) (eq (plus x y) two))))))

/-- Accumulate n+M(n) so summation never needs signed integers. -/
private def magnitude (n m : T) : F :=
  sequence fun u => sequence fun sums =>
    both (mobius n u) (both (sums zero zero) (both
      (every fun i => implies (lt i n) (someN fun s => someN fun x =>
        both (both (sums i s) (u (succ i) x)) (sums (succ i) (plus s x))))
      (someN fun total => both (sums n total)
        (either (eq (plus n m) total) (eq (plus total m) n)))))

/-- ∀ k ≥ 1, ∃ C, ∀ n ≥ 1, |M(n)|^(2k) ≤ C * n^(k+2). -/
def target : Form :=
  (every fun k => implies (le one k) (someN fun c =>
    every fun n => implies (le one n) (someN fun m => someN fun a => someN fun b =>
      both (magnitude n m) (both (power m (plus k k) a)
        (both (power n (succ (succ k)) b) (le a (times c b))))))) 0

theorem closed : target.scoped 0 0 := by decide +kernel
theorem firstOrder : target.firstOrder := by decide +kernel

end Peanis.Mertens

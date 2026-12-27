import Peanis.DAG.Compressed
namespace Peanis.Compressed.Tests
open Peanis.Compressed
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def A : Peanis.Form := .eq .zero .zero
def AA : Peanis.Form := .imp A A
def AAA : Peanis.Form := .imp A AA
def lim : Limits := {}

def base : Packet := {
  terms := #[.zero],
  forms := #[.eq 0 0,.imp 0 0,.imp 0 1],
  contexts := #[.nil,.cons 0 0,.cons 0 1],
  proofs := #[
    ⟨2,0,.hyp⟩,        -- A,A |- A
    ⟨1,1,.intro 0⟩,    -- A |- A→A
    ⟨0,2,.intro 1⟩,    -- |- A→A→A
    ⟨0,0,.law (.refl 0)⟩
  ], root := 3
}

-- Each round supplies the same certified A node twice, so naively expanded
-- primitive tree grows exponentially, whereas rows grow by exactly two.
-- The conclusion A→A→A is also shared at node 2.
def shared : Nat → Packet
  | 0 => base
  | rounds+1 =>
    let p := shared rounds
    let prev := p.root
    let first := p.proofs.size
    let second := first+1
    {p with proofs := p.proofs.push ⟨0,1,.app 0 2 prev⟩ |>.push ⟨0,0,.app 0 first prev⟩, root:=second}

def badForward : Packet := {base with proofs := #[⟨0,1,.intro 0⟩],root:=0}
def badContext : Packet := {base with proofs := #[⟨1,0,.hyp⟩,⟨0,0,.dne 0⟩],root:=1}
def badGoal : Packet := {base with proofs := #[⟨0,1,.law (.refl 0)⟩],root:=0}
def badTerm : Packet := {base with terms := #[.succ 0]}
def badForm : Packet := {base with forms := #[.imp 0 0]}
def badContextForward : Packet := {base with contexts := #[.cons 0 0]}
def badRoot : Packet := {base with root:=99}
def badHyp : Packet := {base with proofs := #[⟨0,0,.hyp⟩],root:=0}
def badLimit : Limits := {lim with maxProofRows:=3}

-- Stock kernel checking of ordinary decidable Boolean computations only.
-- Do not replace these by unchecked native evaluation or a trusted oracle.
example : acceptCompressed lim A base = true := by decide
example : acceptCompressed lim A (shared 8) = true := by decide
example : acceptCompressed lim A badForward = false := by decide
example : acceptCompressed lim A badContext = false := by decide
example : acceptCompressed lim AA badGoal = false := by decide
example : acceptCompressed lim A badTerm = false := by decide
example : acceptCompressed lim A badForm = false := by decide
example : acceptCompressed lim A badContextForward = false := by decide
example : acceptCompressed lim A badRoot = false := by decide
example : acceptCompressed lim A badHyp = false := by decide
example : acceptCompressed badLimit A base = false := by decide
example : acceptCompressed lim AA base = false := by decide

-- Executable benchmark only: no proof credit from evaluation result.
#eval (shared 20).proofs.size
#eval acceptCompressed lim A (shared 20)
theorem checkedShared : Peanis.Derives .pa [] A :=
  acceptCompressed_correct (show acceptCompressed lim A (shared 8)=true from by decide)
#print axioms checkedShared
end Peanis.Compressed.Tests

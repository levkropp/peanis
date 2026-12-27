import Peanis.DAG.Inferred
import Peanis.Correctness
namespace Peanis.Compressed

-- Acceptance implies the original calculus has an accepted tree
-- certificate. This is a Prop-only existence theorem; the compressed
-- executable check never calls check_complete or constructs that tree.
theorem acceptedOld {lim : Limits} {target : Form} {packet : Packet}
    (h : acceptCompressed lim target packet = true) :
    ∃ d, Peanis.accept .pa target d :=
  Peanis.accept_iff.mpr ⟨(acceptCompressed_guards h).1,
    (acceptCompressed_guards h).2, acceptCompressed_correct h⟩

theorem inferredOld {lim : Limits} {target : Form} {packet : InferredPacket}
    (h : acceptInferred lim target packet = true) :
    ∃ d, Peanis.accept .pa target d :=
  Peanis.accept_iff.mpr ⟨(acceptInferred_guards h).1,
    (acceptInferred_guards h).2, acceptInferred_correct h⟩

#print axioms acceptedOld
#print axioms inferredOld

-- Reverse theorem/encoder completeness is deliberately not asserted:
-- finite budgets may reject an otherwise accepted valid old proof, and a
-- formal encoder must prove exact table interpretation and preservation.
-- Semantic soundness of compressed acceptance is independent of an encoder.
end Peanis.Compressed

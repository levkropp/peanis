import Peanis.DAG.Inferred
import Tests.DAG.Tests
namespace Peanis.Compressed.Tests
open Peanis.Compressed

def inferredShared : Nat → InferredPacket
  | 0 => ⟨base.terms,base.forms,#[.hyp,.intro 0,.intro 1,.law (.refl 0)],3,0⟩
  | n+1 =>
    let p:=inferredShared n
    let first:=p.rules.size
    {p with rules:=p.rules.push (.app 0 2 p.root) |>.push (.app 0 first p.root), root:=first+1}
def inferredBadCtx : InferredPacket :=
  -- Same hyp rule is valid under [A], but invalid under []; reuse must
  -- not equate the two local sequents by proof id alone.
  { terms:=#[.zero], forms:=#[.eq 0 0,.imp 0 0],
    rules:=#[.hyp,.intro 0,.app 0 1 0],root:=2,targetForm:=0 }
def inferredBadUnreachableForward : InferredPacket :=
  { inferredShared 0 with rules:= (inferredShared 0).rules.push (.dne 4) }
example : acceptInferred lim A (inferredShared 0)=true := by decide
example : acceptInferred lim A (inferredShared 8)=true := by decide
example : acceptInferred lim A inferredBadCtx=false := by decide
example : acceptInferred lim A inferredBadUnreachableForward=false := by decide
example : acceptInferred lim AA (inferredShared 0)=false := by decide
#eval acceptInferred lim A (inferredShared 20)
theorem checkedInferredShared : Peanis.Derives .pa [] A :=
   acceptInferred_correct (show acceptInferred lim A (inferredShared 8)=true from by decide)
#print axioms checkedInferredShared
end Peanis.Compressed.Tests

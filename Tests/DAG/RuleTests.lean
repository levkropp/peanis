import Peanis.DAG.Inferred
import Tests.DAG.Tests
namespace Peanis.Compressed.Tests
def genSpec : InferredPacket := {
  terms:=#[.zero,.var 0],
  forms:=#[.eq 1 1,.allN 0,.eq 0 0],
  rules:=#[.law (.refl 1),.genN 0,.specN 0 0 1],root:=2,targetForm:=2
}
def substTest : InferredPacket := {
  terms:=#[.zero,.var 0],
  forms:=#[.eq 0 0,.eq 1 0],
  rules:=#[.law (.refl 0),.subst 1 0 0 0 0],root:=1,targetForm:=0
}
def dneTest : InferredPacket := {
  terms:=#[.zero],forms:=#[.eq 0 0,.bot,.imp 0 1,.imp 2 1],
  rules:=#[.hyp,.law (.refl 0),.app 0 0 1,.intro 2,.dne 3],root:=4,targetForm:=0
}
def motive : Peanis.Form:=.eq (.var 0) (.var 0)
def indTest : InferredPacket := {
  terms:=#[.zero,.var 0,.succ 1],
  forms:=#[.eq 1 1,.eq 0 0,.eq 2 2,.imp 0 2,.allN 3,.allN 0,.imp 4 5,.imp 1 6],
  rules:=#[.ind 0],root:=0,targetForm:=7
}
example : acceptInferred lim A genSpec=true := by decide
example : acceptInferred lim A substTest=true := by decide
example : acceptInferred lim A dneTest=true := by decide
example : acceptInferred lim motive.inductionAx indTest=true := by decide
end Peanis.Compressed.Tests

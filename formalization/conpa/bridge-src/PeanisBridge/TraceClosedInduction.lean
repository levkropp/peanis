import PeanisBridge.TraceFoundationInduction
import PeanisBridge.TraceClosureCode
import PeanisBridge.InverseFormulaQuote
namespace PeanisBridge.TraceClosedInduction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceFoundationInduction PeanisBridge.TracePropEntailment PeanisBridge.TraceClosureCode PeanisBridge.TraceGenEmpty PeanisBridge.TraceProofAtoms PeanisBridge.TraceFormulaScope PeanisBridge.TraceModelRelation PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem closedInductionValid {S : V→Prop} {p : V} (hc : (ℒₒᵣ).IsSentence p) (hi : InductionR S p) : ProvableCode (sigmaFormulaCode 0 p) := by
  obtain ⟨b,K,hp,hb,hK,hKS,he⟩ := hi
  subst p
  obtain ⟨d,hd⟩ := foundationIndValid hK
  have hid := closedBodyIdentity hb hc
  rw [he] at hid
  have hg := iterGenValid hd (bv ℒₒᵣ b)
  refine ⟨iterGen d (bv ℒₒᵣ b),?_⟩
  rwa [closedBodyClosureCode hb,hid]

theorem closedInductionTrace {S : V→Prop} {p : V} (hc : (ℒₒᵣ).IsSentence p) (hi : InductionR S p) :
    ∃ d a b k : V, traceRel 0 (sigmaFormulaCode 0 p) d a b k := by
  obtain ⟨d,hd⟩ := closedInductionValid hc hi
  have hp : IsSemiformula ℒₒᵣ 0 p := hc.1
  have hfree : FormulaFreeBound 0 p := by
    intro x hx hm
    rw [hc.freeVariables_eq] at hm
    simp at hm
  have hs := scopeFormulaTrace 0 0 0 p hp hfree
  obtain ⟨a,b,k,h⟩ := acceptClosedTraceRel hd (by simpa using hs)
  exact ⟨d,a,b,k,h⟩
/-- Both actual canonical Foundation PA root branches are verified:
finite PA-minus axioms and arbitrary coded induction axioms. -/
theorem canonicalRootTrace {w p : V} (hw : 𝗣𝗔.IsAxiomWitness w p) (hc : (ℒₒᵣ).IsSentence p) :
    ∃ d a b k : V, traceRel 0 (sigmaFormulaCode 0 p) d a b k := by
  rcases PeanisBridge.InverseFormulaQuote.rootCodeFixedOrInduction hw with h | h
  · simpa [Peanis.Self.codeM,PeanisBridge.InverseTermCode.forkV] using h
  · exact closedInductionTrace hc h
end PeanisBridge.TraceClosedInduction

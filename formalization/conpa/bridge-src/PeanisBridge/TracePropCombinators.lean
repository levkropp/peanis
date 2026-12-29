import PeanisBridge.TracePlusInduction
namespace PeanisBridge.TracePropCombinators
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceGenEmpty PeanisBridge.TraceLogicalProof PeanisBridge.TraceSpecProof PeanisBridge.TracePlusInduction PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

inductive TForm where
  | atom : Nat → TForm
  | bot : TForm
  | imp : TForm → TForm → TForm
  deriving DecidableEq

def TForm.neg (p : TForm) : TForm := .imp p .bot
def TForm.conj (p q : TForm) : TForm := TForm.neg (TForm.imp p q.neg)
def TForm.disj (p q : TForm) : TForm := .imp p.neg q

def TForm.eval (ρ : Nat→V) : TForm→V
  | .atom i => ρ i
  | .bot => 0
  | .imp p q => impCode (p.eval ρ) (q.eval ρ)

inductive TDerives : List TForm → TForm → Type where
  | hyp {g p} : p ∈ g → TDerives g p
  | intro {g p q} : TDerives (p::g) q → TDerives g (.imp p q)
  | app {g p q} : TDerives g (.imp p q) → TDerives g p → TDerives g q
  | dne {g p} : TDerives g p.neg.neg → TDerives g p

def TDerives.code (ρ : Nat→V) : {g : List TForm} → {p : TForm} → TDerives g p → V
  | _, _, .hyp _ => forkV 1 0
  | _, _, .intro d => forkV 3 (d.code ρ)
  | _, _, @TDerives.app _ p _ d e => proofApp (p.eval ρ) (d.code ρ) (e.code ρ)
  | _, _, .dne d => forkV 5 (d.code ρ)

def ctxCode (ρ : Nat→V) : List TForm→V
  | [] => 0
  | p::g => ctxCons (p.eval ρ) (ctxCode ρ g)

theorem formEval (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) (p : TForm) : PAForm (p.eval ρ) := by
  induction p with
  | atom i => exact hρ i
  | bot => exact paBot
  | imp p q hp hq => exact paImp hp hq

theorem ctxEval (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) (g : List TForm) : HasAtom 6 (ctxCode ρ g) := by
  induction g with
  | nil => exact emptyCtx
  | cons p g ih => exact ctxConsSort ih (formEval ρ hρ p).1

theorem memberEval (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) {g : List TForm} {p : TForm} (h : p∈g) :
    HasAtom 18 (forkV (p.eval ρ) (ctxCode ρ g)) := by
  induction g with
  | nil => exact False.elim (by simpa using h)
  | cons q g ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact contextHead (ctxEval ρ hρ g) (formEval ρ hρ p).1
    · exact contextTail (ctxEval ρ hρ g) (formEval ρ hρ p).1 (formEval ρ hρ q).1 (ih ht)

theorem propProofCode (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) {g p} (d : TDerives g p) :
    HasAtom 5 (d.code ρ) ∧ PAContextChecks (ctxCode ρ g) (p.eval ρ) (d.code ρ) := by
  induction d with
  | hyp h => exact ⟨proofHypSort,paHyp (ctxEval ρ hρ _) (formEval ρ hρ _).1 (memberEval ρ hρ h)⟩
  | intro d ih => exact ⟨introSort ih.1,paIntro (ctxEval ρ hρ _) (formEval ρ hρ _ ) (formEval ρ hρ _).1 ih.1 ih.2⟩
  | app d e ihd ihe => exact ⟨appSort (formEval ρ hρ _).1 ihd.1 ihe.1,paApp (ctxEval ρ hρ _) (formEval ρ hρ _) (formEval ρ hρ _).1 ihd.1 ihe.1 ihd.2 ihe.2⟩
  | dne d ih => exact ⟨dneSort ih.1,paDne (ctxEval ρ hρ _) (formEval ρ hρ _).1 ih.1 ih.2⟩

theorem propEmpty (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) {p} (d : TDerives [] p) : PAEmptyValid (p.eval ρ) (d.code ρ) := by
  have h := propProofCode ρ hρ d
  refine ⟨formEval ρ hρ p,h.1,?_⟩
  simpa [ctxCode,PAContextChecks,PAEmptyChecks,forkV] using h.2
end PeanisBridge.TracePropCombinators

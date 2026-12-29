import PeanisBridge.TracePropCombinators
namespace PeanisBridge.TracePropComplete
open PeanisBridge.TracePropCombinators

noncomputable section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def TForm.atoms : TForm→List Nat
  | .atom i => [i]
  | .bot => []
  | .imp p q => atoms p ++ atoms q

def TForm.evalBool (v : Nat→Bool) : TForm→Bool
  | .atom i => v i
  | .bot => false
  | .imp p q => !evalBool v p || evalBool v q

def signed (b : Bool) (p : TForm) : TForm := if b then p else p.neg

def weaken {g g' : List TForm} {p : TForm} (d : TDerives g p) (h : ∀ q, q∈g → q∈g') : TDerives g' p := by
  induction d generalizing g' with
  | hyp hm => exact .hyp (h _ hm)
  | intro d ih =>
    apply TDerives.intro; apply ih
    intro r hr; rcases List.mem_cons.mp hr with he | hm
    · exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons.mpr (.inr (h r hm))
  | app d e ihd ihe => exact .app (ihd h) (ihe h)
  | dne d ih => exact .dne (ih h)

def addHyp {g : List TForm} {p : TForm} (q : TForm) (d : TDerives g p) : TDerives (q::g) p := weaken d (fun _ h=>List.mem_cons.mpr (.inr h))

def explode {g : List TForm} {p : TForm} (d : TDerives g .bot) : TDerives g p := .dne (.intro (addHyp p.neg d))

def splitCase {g : List TForm} {p q : TForm} (ht : TDerives (q::g) p) (hf : TDerives (q.neg::g) p) : TDerives g p := by
  apply TDerives.dne; apply TDerives.intro
  let hNP : TDerives (p.neg::g) p.neg := .hyp (by simp)
  have hNQ : TDerives (p.neg::g) q.neg := by
    apply TDerives.intro
    have hP : TDerives (q::p.neg::g) p := weaken ht (by intro r hr; simp only [List.mem_cons] at *; tauto)
    exact .app (addHyp q hNP) hP
  have hImp : TDerives (p.neg::g) (.imp q.neg p) := by
    apply TDerives.intro
    exact weaken hf (by intro r hr; simp only [List.mem_cons] at *; tauto)
  exact .app hNP (.app hImp hNQ)

def assigned (p : TForm) (v : Nat→Bool) (g : List TForm)
    (h : ∀ i, i∈TForm.atoms p → signed (v i) (.atom i) ∈ g) : TDerives g (signed (TForm.evalBool v p) p) := by
  induction p generalizing g with
  | atom i => exact .hyp (h i (by simp [TForm.atoms]))
  | bot => exact .intro (.hyp (by simp))
  | imp p q ihp ihq =>
    have hp : ∀ i, i∈TForm.atoms p → signed (v i) (.atom i) ∈ g := fun i hi=>h i (by simp [TForm.atoms,hi])
    have hq : ∀ i, i∈TForm.atoms q → signed (v i) (.atom i) ∈ g := fun i hi=>h i (by simp [TForm.atoms,hi])
    have dP := ihp g hp
    have dQ := ihq g hq
    cases ep : TForm.evalBool v p <;> cases eq : TForm.evalBool v q
    · have hnP : TDerives g p.neg := by simpa [signed,ep] using dP
      simp only [TForm.evalBool,ep,eq,Bool.not_false,Bool.true_or,signed,ite_true]
      exact .intro (explode (.app (addHyp p hnP) (.hyp (by simp))))
    · have hQ : TDerives g q := by simpa [signed,eq] using dQ
      simp only [TForm.evalBool,ep,eq,Bool.not_false,Bool.true_or,signed,ite_true]
      exact .intro (addHyp p hQ)
    · have hP : TDerives g p := by simpa [signed,ep] using dP
      have hnQ : TDerives g q.neg := by simpa [signed,eq] using dQ
      simp only [TForm.evalBool,ep,eq,Bool.not_true,Bool.false_or,signed,ite_false]
      exact .intro (.app (addHyp (.imp p q) hnQ) (.app (.hyp (by simp)) (addHyp (.imp p q) hP)))
    · have hQ : TDerives g q := by simpa [signed,eq] using dQ
      simp only [TForm.evalBool,ep,eq,Bool.not_true,Bool.false_or,signed,ite_true]
      exact .intro (addHyp p hQ)

def setVal (v : Nat→Bool) (i : Nat) (b : Bool) : Nat→Bool := fun j=>if j=i then b else v j

def completeAux (p : TForm) (xs : List Nat) (v : Nat→Bool) (g : List TForm)
    (h : ∀ i, i∈TForm.atoms p → i∉xs → signed (v i) (.atom i) ∈ g)
    (ht : ∀ v, TForm.evalBool v p=true) : TDerives g p := by
  induction xs generalizing v g with
  | nil =>
    have d := assigned p v g (fun i hi=>h i hi (by simp))
    simpa [signed,ht v] using d
  | cons i xs ih =>
    apply splitCase (q:=TForm.atom i)
    · apply ih (setVal v i true) _
      intro j hj hnj
      by_cases he : j=i
      · subst j; simp [setVal,signed]
      · simp only [setVal,he,ite_false]
        exact List.mem_cons.mpr (.inr (h j hj (by simpa [List.mem_cons,he] using hnj)))
    · apply ih (setVal v i false) _
      intro j hj hnj
      by_cases he : j=i
      · subst j; simp [setVal,signed]
      · simp only [setVal,he,ite_false]
        exact List.mem_cons.mpr (.inr (h j hj (by simpa [List.mem_cons,he] using hnj)))

def complete (p : TForm) (ht : ∀ v, TForm.evalBool v p=true) : TDerives [] p :=
  completeAux p (TForm.atoms p) (fun _=>false) [] (fun i hi hni=>False.elim (hni hi)) ht
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TracePAFormula PeanisBridge.TraceGenEmpty
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Every fixed host propositional tautology yields an actual Peanis PA
proof code, checked in every arithmetic model for arbitrary assigned codes. -/
theorem tautology (ρ : Nat→V) (hρ : ∀ i, PAForm (ρ i)) (p : TForm) (ht : ∀ v, TForm.evalBool v p=true) :
    PAEmptyValid (p.eval ρ) ((complete p ht).code ρ) := propEmpty ρ hρ (complete p ht)
end
end PeanisBridge.TracePropComplete

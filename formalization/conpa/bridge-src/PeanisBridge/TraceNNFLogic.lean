import PeanisBridge.TracePropEntailment
namespace PeanisBridge.TraceNNFLogic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceGenEmpty PeanisBridge.TraceReopenFormula PeanisBridge.TraceQuantifierLogic PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev a : TForm := .atom 0
abbrev b : TForm := .atom 1
abbrev c : TForm := .atom 2
abbrev d : TForm := .atom 3
local infixr:30 " ⟶ " => TForm.imp

def rho4 (p q r s : V) (i : Nat) : V := if i=0 then p else if i=1 then q else if i=2 then r else s

theorem rho4Good {p q r s : V} (hp : PAForm p) (hq : PAForm q) (hr : PAForm r) (hs : PAForm s) : ∀ i, PAForm (rho4 p q r s i) := by
  intro i; unfold rho4; split_ifs <;> assumption

@[simp] theorem evalAtom (ρ : Nat→V) (i : Nat) : (TForm.atom i).eval ρ = ρ i := rfl
@[simp] theorem evalBot (ρ : Nat→V) : (TForm.bot).eval ρ = 0 := rfl
@[simp] theorem evalImp (ρ : Nat→V) (p q : TForm) : (p ⟶ q).eval ρ = impCode (p.eval ρ) (q.eval ρ) := rfl
@[simp] theorem evalNeg (ρ : Nat→V) (p : TForm) : p.neg.eval ρ = negCode (p.eval ρ) := rfl
@[simp] theorem evalConj (ρ : Nat→V) (p q : TForm) : (p.conj q).eval ρ = andCode (p.eval ρ) (q.eval ρ) := rfl
@[simp] theorem evalDisj (ρ : Nat→V) (p q : TForm) : (p.disj q).eval ρ = orCode (p.eval ρ) (q.eval ρ) := rfl

theorem equivRefl {p : V} (hp : PAForm p) : EquivalentCode p p := ⟨impRefl hp,impRefl hp⟩
theorem equivSymm {p q : V} (h : EquivalentCode p q) : EquivalentCode q p := ⟨h.2,h.1⟩
theorem equivTrans {p q r : V} (hp : PAForm p) (hq : PAForm q) (hr : PAForm r) (h₁ : EquivalentCode p q) (h₂ : EquivalentCode q r) : EquivalentCode p r :=
  ⟨impTrans hp hq hr h₁.1 h₂.1,impTrans hr hq hp h₂.2 h₁.2⟩

theorem equivNeg {p q : V} (hp : PAForm p) (hq : PAForm q) (h : EquivalentCode p q) : EquivalentCode (negCode p) (negCode q) := by
  let ρ := rho4 p q p p
  have H := rho4Good hp hq hp hp
  constructor
  · have r := autoProp ρ H [b⟶a] (a.neg⟶b.neg)
      (by intro t ht; simp at ht; subst t; simpa [ρ,rho4,ImpValid] using h.2)
      (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [foldImp,TForm.evalBool,TForm.neg,h0,h1])
    simpa [ρ,rho4,ImpValid] using r
  · have r := autoProp ρ H [a⟶b] (b.neg⟶a.neg)
      (by intro t ht; simp at ht; subst t; simpa [ρ,rho4,ImpValid] using h.1)
      (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [foldImp,TForm.evalBool,TForm.neg,h0,h1])
    simpa [ρ,rho4,ImpValid] using r

theorem doubleNegEquiv {p : V} (hp : PAForm p) : EquivalentCode p (negCode (negCode p)) := by
  constructor
  · have h := tautology (fun _=>p) (fun _=>hp) (a⟶a.neg.neg) (by intro v; cases h0:v 0 <;> simp [TForm.evalBool,TForm.neg,h0])
    exact ⟨_,h⟩
  · have h := tautology (fun _=>p) (fun _=>hp) (a.neg.neg⟶a) (by intro v; cases h0:v 0 <;> simp [TForm.evalBool,TForm.neg,h0])
    exact ⟨_,h⟩

theorem trueNegEquiv : EquivalentCode (0:V) (negCode (impCode 0 0)) := by
  constructor
  · have h := tautology (fun _=>(0:V)) (fun _=>paBot) (TForm.bot ⟶ (TForm.bot ⟶ TForm.bot).neg) (by intro v; rfl)
    exact ⟨_,h⟩
  · have h := tautology (fun _=>(0:V)) (fun _=>paBot) ((TForm.bot ⟶ TForm.bot).neg ⟶ TForm.bot) (by intro v; rfl)
    exact ⟨_,h⟩

theorem andNegEquiv {p q np nq : V} (hp : PAForm p) (hq : PAForm q) (hnp : PAForm np) (hnq : PAForm nq)
    (h₁ : EquivalentCode np (negCode p)) (h₂ : EquivalentCode nq (negCode q)) : EquivalentCode (orCode np nq) (negCode (andCode p q)) := by
  let ρ := rho4 p q np nq
  have H := rho4Good hp hq hnp hnq
  have hs : ∀ t∈[c⟶a.neg,a.neg⟶c,d⟶b.neg,b.neg⟶d], ProvableCode (t.eval ρ) := by
    intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simpa [ρ,rho4,ImpValid] using h₁.1
    · simpa [ρ,rho4,ImpValid] using h₁.2
    · simpa [ρ,rho4,ImpValid] using h₂.1
    · simpa [ρ,rho4,ImpValid] using h₂.2
  constructor
  · have r := autoProp ρ H _ ((c.disj d) ⟶ (a.conj b).neg) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> cases h3:v 3 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.conj,TForm.disj,h0,h1,h2,h3])
    simpa [ρ,rho4,ImpValid] using r
  · have r := autoProp ρ H _ ((a.conj b).neg ⟶ (c.disj d)) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> cases h3:v 3 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.conj,TForm.disj,h0,h1,h2,h3])
    simpa [ρ,rho4,ImpValid] using r

theorem orNegEquiv {p q np nq : V} (hp : PAForm p) (hq : PAForm q) (hnp : PAForm np) (hnq : PAForm nq)
    (h₁ : EquivalentCode np (negCode p)) (h₂ : EquivalentCode nq (negCode q)) : EquivalentCode (andCode np nq) (negCode (orCode p q)) := by
  let ρ := rho4 p q np nq
  have H := rho4Good hp hq hnp hnq
  have hs : ∀ t∈[c⟶a.neg,a.neg⟶c,d⟶b.neg,b.neg⟶d], ProvableCode (t.eval ρ) := by
    intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simpa [ρ,rho4,ImpValid] using h₁.1
    · simpa [ρ,rho4,ImpValid] using h₁.2
    · simpa [ρ,rho4,ImpValid] using h₂.1
    · simpa [ρ,rho4,ImpValid] using h₂.2
  constructor
  · have r := autoProp ρ H _ ((c.conj d) ⟶ (a.disj b).neg) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> cases h3:v 3 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.conj,TForm.disj,h0,h1,h2,h3])
    simpa [ρ,rho4,ImpValid] using r
  · have r := autoProp ρ H _ ((a.disj b).neg ⟶ (c.conj d)) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> cases h3:v 3 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.conj,TForm.disj,h0,h1,h2,h3])
    simpa [ρ,rho4,ImpValid] using r

theorem impNNFEquiv {p q np : V} (hp : PAForm p) (hq : PAForm q) (hnp : PAForm np) (h : EquivalentCode np (negCode p)) : EquivalentCode (orCode np q) (impCode p q) := by
  let ρ := rho4 p q np p
  have H := rho4Good hp hq hnp hp
  have hs : ∀ t∈[c⟶a.neg,a.neg⟶c], ProvableCode (t.eval ρ) := by
    intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl|rfl
    · simpa [ρ,rho4,ImpValid] using h.1
    · simpa [ρ,rho4,ImpValid] using h.2
  constructor
  · have r := autoProp ρ H _ ((c.disj b)⟶(a⟶b)) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.disj,h0,h1,h2])
    simpa [ρ,rho4,ImpValid] using r
  · have r := autoProp ρ H _ ((a⟶b)⟶(c.disj b)) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [foldImp,TForm.evalBool,TForm.neg,TForm.disj,h0,h1,h2])
    simpa [ρ,rho4,ImpValid] using r

theorem equivAll {p p' q q' : V} (hp : Reopenable p p') (hq : Reopenable q q') (h : EquivalentCode p q) : EquivalentCode (allCode p) (allCode q) := by
  obtain ⟨dp,hp'⟩ := h.1
  obtain ⟨dq,hq'⟩ := h.2
  exact ⟨⟨_,forallMono hp hq hp'⟩,⟨_,forallMono hq hp hq'⟩⟩
end PeanisBridge.TraceNNFLogic

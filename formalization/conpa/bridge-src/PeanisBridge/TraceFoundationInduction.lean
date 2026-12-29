import PeanisBridge.TraceNNFExact
import PeanisBridge.TracePlusInduction
import Foundation.FirstOrder.Incompleteness.Definability
namespace PeanisBridge.TraceFoundationInduction
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceStepProofTransport
open PeanisBridge.TraceHasAtom PeanisBridge.TracePAFormula PeanisBridge.TraceGenEmpty PeanisBridge.TraceReopenFormula PeanisBridge.TraceQuantifierLogic PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceNNFExact PeanisBridge.TraceStepTemplate PeanisBridge.TraceStepUniversal PeanisBridge.TracePlusInduction PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local infixr:30 " ⟶ " => TForm.imp

theorem equivImp {p p' q q' : V} (hp : PAForm p) (hp' : PAForm p') (hq : PAForm q) (hq' : PAForm q')
    (h₁ : EquivalentCode p p') (h₂ : EquivalentCode q q') : EquivalentCode (impCode p q) (impCode p' q') := by
  let ρ := rho4 p q p' q'
  have H := rho4Good hp hq hp' hq'
  have hs : ∀ t∈[a⟶c,c⟶a,b⟶d,d⟶b], ProvableCode (t.eval ρ) := by
    intro t ht; simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simpa [ρ,rho4,ImpValid] using h₁.1
    · simpa [ρ,rho4,ImpValid] using h₁.2
    · simpa [ρ,rho4,ImpValid] using h₂.1
    · simpa [ρ,rho4,ImpValid] using h₂.2
  constructor
  · have r := autoProp ρ H _ ((a⟶b)⟶(c⟶d)) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> cases h3:v 3 <;> simp [foldImp,TForm.evalBool,h0,h1,h2,h3])
    simpa [ρ,rho4,ImpValid] using r
  · have r := autoProp ρ H _ ((c⟶d)⟶(a⟶b)) hs (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> cases h3:v 3 <;> simp [foldImp,TForm.evalBool,h0,h1,h2,h3])
    simpa [ρ,rho4,ImpValid] using r

theorem substCodeCast {k : Nat} (t : ArithmeticSemiterm ℕ k) : ((substCode t : Nat) : V) = ?[(⌜t⌝ : V)] := by
  unfold substCode
  rw [← Semiterm.quote_eq_encode' (V:=V) (![t])]
  simp [SemitermVec.val,Semiterm.quote_def]

theorem zeroSubstCast : ((substCode (‘0’ : ArithmeticSemiterm ℕ 0) : Nat) : V) = ?[(𝟎:V)] := by
  rw [substCodeCast]
  simp [Semiterm.quote_def,foundationPlus,Bootstrapping.Arithmetic.typedNumeral]

theorem plusSubstCast : ((substCode (‘#0 + 1’ : ArithmeticSemiterm ℕ 1) : Nat) : V) = ?[(foundationPlus : V)] := by
  rw [substCodeCast]
  simp [Semiterm.quote_def,foundationPlus,Bootstrapping.Arithmetic.typedNumeral]

noncomputable def foundationZeroBody (p : V) : V := subst ℒₒᵣ ?[(𝟎 : V)] p
noncomputable def foundationInner (p : V) : V := imp ℒₒᵣ p (plusFoundationBody p)
noncomputable def foundationMid (p : V) : V := imp ℒₒᵣ (^∀ (foundationInner p)) (^∀ p)

theorem foundationZeroSort {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : IsSemiformula ℒₒᵣ 0 (foundationZeroBody p) :=
  hp.subst (IsSemitermVec.singleton.mpr (by simp))

theorem foundationInnerSort {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : IsSemiformula ℒₒᵣ 1 (foundationInner p) :=
  IsSemiformula.imp.mpr ⟨hp,plusFoundationSort hp⟩

theorem foundationMidSort {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : IsSemiformula ℒₒᵣ 0 (foundationMid p) :=
  IsSemiformula.imp.mpr ⟨IsSemiformula.all.mpr (by simpa using foundationInnerSort hp),IsSemiformula.all.mpr (by simpa using hp)⟩

theorem indBodyValExact (p : V) : indBodyVal p = imp ℒₒᵣ (foundationZeroBody p) (foundationMid p) := by
  unfold indBodyVal foundationZeroBody foundationMid foundationInner plusFoundationBody
  rw [zeroSubstCast,plusSubstCast]

theorem indBodyValSort {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : IsSemiformula ℒₒᵣ 0 (indBodyVal p) := by
  rw [indBodyValExact]
  exact IsSemiformula.imp.mpr ⟨foundationZeroSort hp,foundationMidSort hp⟩

theorem foundationIndEquivalent {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : EquivalentCode (sigmaFormulaCode 0 (indBodyVal p)) (plusIndCode p) := by
  have hpPlus := plusFoundationSort hp
  have hpInner := foundationInnerSort hp
  have hP := paFormulaTrace 1 _ hp.isUFormula
  have hPlus := plusBodyForm hp
  obtain ⟨P',hRP⟩ := reopenFormula hp
  obtain ⟨plus',hRPlus⟩ := reopenFormula hpPlus
  obtain ⟨inner',hRInner⟩ := reopenFormula hpInner
  have hEqInner : EquivalentCode (sigmaFormulaCode 1 (foundationInner p)) (impCode (sigmaFormulaCode 1 p) (plusBody p)) := impExact hp hpPlus
  have hEqAll := equivAll hRInner (reopenImp hRP hRPlus) hEqInner
  have hFAll : PAForm (allCode (sigmaFormulaCode 1 (foundationInner p))) := paAll (paFormulaTrace 1 _ hpInner.isUFormula)
  have hA := stepAssumptionForm hp
  have hAllP := paAll hP
  have hEqMid : EquivalentCode (sigmaFormulaCode 0 (foundationMid p)) (impCode (allCode (sigmaFormulaCode 1 (foundationInner p))) (allCode (sigmaFormulaCode 1 p))) := by
    have hL : IsSemiformula ℒₒᵣ 0 (^∀ (foundationInner p)) := IsSemiformula.all.mpr (by simpa using hpInner)
    have hR : IsSemiformula ℒₒᵣ 0 (^∀ p) := IsSemiformula.all.mpr (by simpa using hp)
    have h := impExact hL hR
    rw [sigmaFormulaCode_all _ hpInner.isUFormula,sigmaFormulaCode_all _ hp.isUFormula] at h
    simpa [foundationMid] using h
  have hEqMid' := equivTrans (paFormulaTrace 0 _ (foundationMidSort hp).isUFormula) (paImp hFAll hAllP) (paImp hA hAllP)
    hEqMid (equivImp hFAll hA hAllP hAllP hEqAll (equivRefl hAllP))
  have hEq : EquivalentCode (sigmaFormulaCode 0 (indBodyVal p)) (impCode (zeroBody p) (sigmaFormulaCode 0 (foundationMid p))) := by
    rw [indBodyValExact]
    exact impExact (foundationZeroSort hp) (foundationMidSort hp)
  exact equivTrans (paFormulaTrace 0 _ (indBodyValSort hp).isUFormula) (paImp (zeroBodyForm hp) (paFormulaTrace 0 _ (foundationMidSort hp).isUFormula)) (paImp (zeroBodyForm hp) (paImp hA hAllP)) hEq
    (equivImp (zeroBodyForm hp) (zeroBodyForm hp) (paFormulaTrace 0 _ (foundationMidSort hp).isUFormula) (paImp hA hAllP) (equivRefl (zeroBodyForm hp)) hEqMid')

/-- Exact Foundation arithmetic induction body (including its NNF logic and
literal #0+1 substitution) has an actual internal Peanis PA derivation. -/
theorem foundationIndValid {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) : ProvableCode (sigmaFormulaCode 0 (indBodyVal p)) := by
  obtain ⟨d,hd⟩ := plusIndValid hp
  obtain ⟨e,he⟩ := (foundationIndEquivalent hp).2
  exact ⟨_,emptyApp hd.1 (paFormulaTrace 0 _ (indBodyValSort hp).isUFormula) he hd⟩
end PeanisBridge.TraceFoundationInduction

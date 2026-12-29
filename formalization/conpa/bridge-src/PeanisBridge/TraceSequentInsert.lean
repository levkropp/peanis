import PeanisBridge.TraceSequentInitial
namespace PeanisBridge.TraceSequentInsert
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode PeanisBridge.TracePAFormula PeanisBridge.TracePropCombinators PeanisBridge.TracePropComplete PeanisBridge.TracePropEntailment PeanisBridge.TraceNNFLogic PeanisBridge.TraceSequentFold PeanisBridge.TraceSequentLogic PeanisBridge.TraceSequentInitial
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
local infixr:30 " ⟶ " => TForm.imp
local instance orCodeDefinable : 𝚺ᴬ₁-Function₂ (orCode : V→V→V) := orCode.defined.to_definable

theorem orCongr {p p' q q' : V} (hp : PAForm p) (hp' : PAForm p') (hq : PAForm q) (hq' : PAForm q') (h₁ : EquivalentCode p p') (h₂ : EquivalentCode q q') : EquivalentCode (orCode p q) (orCode p' q') :=
  ⟨orMono hp hq hp' hq' h₁.1 h₂.1,orMono hp' hq' hp hq h₁.2 h₂.2⟩

theorem orDuplicate {p q : V} (hp : PAForm p) (hq : PAForm q) : EquivalentCode (orCode p q) (orCode p (orCode p q)) := by
  let ρ := rho4 p q p p
  have hρ := rho4Good hp hq hp hp
  constructor
  · have h := tautology ρ hρ ((a.disj b)⟶(a.disj (a.disj b))) (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [TForm.evalBool,TForm.disj,TForm.neg,h0,h1])
    exact ⟨_,by simpa [ρ,rho4] using h⟩
  · have h := tautology ρ hρ ((a.disj (a.disj b))⟶(a.disj b)) (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> simp [TForm.evalBool,TForm.disj,TForm.neg,h0,h1])
    exact ⟨_,by simpa [ρ,rho4] using h⟩

theorem orWeave {p q r : V} (hp : PAForm p) (hq : PAForm q) (hr : PAForm r) : EquivalentCode (orCode p (orCode q r)) (orCode q (orCode p r)) := by
  let ρ := rho4 p q r r
  have hρ := rho4Good hp hq hr hr
  constructor
  · have h := tautology ρ hρ ((a.disj (b.disj c))⟶(b.disj (a.disj c))) (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [TForm.evalBool,TForm.disj,TForm.neg,h0,h1,h2])
    exact ⟨_,by simpa [ρ,rho4] using h⟩
  · have h := tautology ρ hρ ((b.disj (a.disj c))⟶(a.disj (b.disj c))) (by intro v; cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp [TForm.evalBool,TForm.disj,TForm.neg,h0,h1,h2])
    exact ⟨_,by simpa [ρ,rho4] using h⟩

theorem seqAccInsertBefore (s p k : V) : k≤p → seqAcc (insert p s) k = seqAcc s k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih =>
    intro hk
    have hlt : k<p := lt_iff_succ_le.mpr hk
    rw [seqAcc_succ (insert p s) k,seqAcc_succ s k,ih (le_of_lt hlt)]
    by_cases hm : k∈s
    · have hm' : k∈insert p s := mem_bitInsert_iff.mpr (Or.inr hm)
      rw [if_pos hm',if_pos hm]
    · have hm' : ¬ k∈insert p s := fun hx=> (mem_bitInsert_iff.mp hx).elim (ne_of_lt hlt) hm
      rw [if_neg hm',if_neg hm]

theorem seqAccInsertAfter {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : IsSemiformula ℒₒᵣ 0 p) (k : V) : p<k → EquivalentCode (seqAcc (insert p s) k) (orCode (sigmaFormulaCode 0 p) (seqAcc s k)) := by
  have hi : IsFormulaSet ℒₒᵣ (insert p s) := IsFormulaSet.insert_iff.mpr ⟨hp,hs⟩
  have hpf := paFormulaTrace 0 _ hp.isUFormula
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => intro h; exact False.elim (not_lt_zero h)
  | succ k ih =>
    intro h
    have hle : p≤k := lt_succ_iff_le.mp h
    have hsF := seqAccForm hs k
    have hiF := seqAccForm hi k
    rcases lt_or_eq_of_le hle with hlt | he
    · have hih := ih hlt
      rw [seqAcc_succ,seqAcc_succ]
      by_cases hm : k∈s
      · have hkF := paFormulaTrace 0 _ (hs k hm).isUFormula
        have h1 := orCongr hkF hkF hiF (paOr hpf hsF) (equivRefl hkF) hih
        have h2 := orWeave hkF hpf hsF
        simpa [mem_bitInsert_iff,hm,ne_of_gt hlt] using equivTrans (paOr hkF hiF) (paOr hkF (paOr hpf hsF)) (paOr hpf (paOr hkF hsF)) h1 h2
      · simpa [mem_bitInsert_iff,hm,ne_of_gt hlt] using hih
    · subst k
      rw [seqAcc_succ,seqAcc_succ,seqAccInsertBefore s p p le_rfl]
      by_cases hm : p∈s
      · simpa [hm] using orDuplicate hpf hsF
      · simpa [hm] using equivRefl (paOr hpf hsF)

theorem sequentInsert {s p : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : IsSemiformula ℒₒᵣ 0 p) : EquivalentCode (sequentCode (insert p s)) (orCode (sigmaFormulaCode 0 p) (sequentCode s)) := by
  have hlt : p<insert p s := lt_of_mem (mem_insert p s)
  have h := seqAccInsertAfter hs hp (insert p s+s) (lt_of_lt_of_le hlt le_self_add)
  rw [seqAccStable (insert p s) (insert p s) le_rfl s,add_comm (insert p s) s,seqAccStable s s le_rfl (insert p s)] at h
  exact h
end PeanisBridge.TraceSequentInsert

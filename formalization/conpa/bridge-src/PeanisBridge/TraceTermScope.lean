import PeanisBridge.TraceManyPremise
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables

namespace PeanisBridge.TraceTermScope
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceTermSyntax PeanisBridge.TraceModelRelation PeanisBridge.TraceLess PeanisBridge.TraceManyPremise
open PeanisBridge.InverseTermCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def ScopeT (d t : V) : Prop := HasAtom 9 (forkV d t)
instance scopeTDefinable : 𝚺ᴬ₁-Relation (ScopeT : V→V→Prop) := by
  unfold ScopeT forkV; definability

theorem scopeVar (d z : V) (h : z<d) : ScopeT d (forkV 0 z) := by
  have h := hasThreeTwo 46 0 0 8 9 (.slot 1) (.slot 0) (.pair (.slot 0) (.slot 1))
    (.pair (.slot 1) (p_v (.slot 0))) d z
    (by simpa [codeModel,Peanis.push] using hasNumTrace d)
    (by simpa [codeModel,Peanis.push] using hasNumTrace z)
    (by simpa [codeModel,Peanis.push,forkV] using hasLessTrace h) (by rfl)
  simpa [ScopeT,p_v,codeModel,Peanis.push,forkV] using h

theorem scopeZero (d : V) : ScopeT d (forkV 1 0) := by
  have h := hasUnary 47 0 9 (.pair (.slot 0) p_zero) d (hasNumTrace d) (by rfl)
  simpa [ScopeT,p_zero,codeModel,Peanis.push,forkV] using h

theorem scopeSucc {d a : V} (ha : HasAtom 2 a) (hs : ScopeT d a) : ScopeT d (forkV 2 a) := by
  have h := hasThreeTwo 48 0 2 9 9 (.slot 1) (.slot 0) (.pair (.slot 1) (.slot 0))
    (.pair (.slot 1) (p_succ (.slot 0))) d a
    (by simpa [codeModel,Peanis.push] using hasNumTrace d)
    (by simpa [codeModel,Peanis.push] using ha)
    (by simpa [ScopeT,codeModel,Peanis.push,forkV] using hs) (by rfl)
  simpa [ScopeT,p_succ,codeModel,Peanis.push,forkV] using h

theorem scopeAdd {d a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) (hsa : ScopeT d a) (hsb : ScopeT d b) : ScopeT d (forkV 3 (forkV a b)) := by
  have h := hasFiveThree 49 0 2 2 9 9 9 (.slot 2) (.slot 1) (.slot 0) (.pair (.slot 2) (.slot 1)) (.pair (.slot 2) (.slot 0))
    (.pair (.slot 2) (p_add (.slot 1) (.slot 0))) d a b
    (by simpa [codeModel,Peanis.push] using hasNumTrace d)
    (by simpa [codeModel,Peanis.push] using ha) (by simpa [codeModel,Peanis.push] using hb)
    (by simpa [ScopeT,codeModel,Peanis.push,forkV] using hsa)
    (by simpa [ScopeT,codeModel,Peanis.push,forkV] using hsb) (by rfl)
  simpa [ScopeT,p_add,codeModel,Peanis.push,forkV] using h

theorem scopeMul {d a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) (hsa : ScopeT d a) (hsb : ScopeT d b) : ScopeT d (forkV 4 (forkV a b)) := by
  have h := hasFiveThree 50 0 2 2 9 9 9 (.slot 2) (.slot 1) (.slot 0) (.pair (.slot 2) (.slot 1)) (.pair (.slot 2) (.slot 0))
    (.pair (.slot 2) (p_mul (.slot 1) (.slot 0))) d a b
    (by simpa [codeModel,Peanis.push] using hasNumTrace d)
    (by simpa [codeModel,Peanis.push] using ha) (by simpa [codeModel,Peanis.push] using hb)
    (by simpa [ScopeT,codeModel,Peanis.push,forkV] using hsa)
    (by simpa [ScopeT,codeModel,Peanis.push,forkV] using hsb) (by rfl)
  simpa [ScopeT,p_mul,codeModel,Peanis.push,forkV] using h

/-- Bound the free-variable indices by a supplied arbitrary model bound.
    The membership test is on Foundation's genuine finite HFS set. -/
def FreeBound (m t : V) : Prop := ∀ x<termFreeVariables ℒₒᵣ t, x ∈ termFreeVariables ℒₒᵣ t → x<m

instance freeBoundDefinable {Γ : Polarity} : Γᴬ_[1]-Relation (FreeBound : V→V→Prop) := by
  unfold FreeBound; definability

theorem freeBoundOfMem {m t x : V} (h : FreeBound m t) (hx : x ∈ termFreeVariables ℒₒᵣ t) : x<m := h x (lt_of_mem hx) hx

theorem freeBoundNth {m k f v i : V} (hf : (ℒₒᵣ).IsFunc k f) (hv : IsUTermVec ℒₒᵣ k v) (hi : i<k)
    (h : FreeBound m (^func k f v)) : FreeBound m v.[i] := by
  intro x _ hx
  apply freeBoundOfMem h
  rw [termFreeVariables_func hf hv,mem_listUnion_iff]
  exact ⟨i,by simpa [len_termFreeVariablesVec hv] using hi,by rwa [nth_termFreeVariablesVec hv hi]⟩

/-- Exact actual numerical scope trace for any model-internal semiterm with
    bound depth n and free indices below m. Peanis places free variables at n+x. -/
theorem scopeTermTrace (n m t : V) (ht : IsSemiterm ℒₒᵣ n t) (hb : FreeBound m t) : ScopeT (n+m) (sigmaTermCode n t) := by
  revert hb
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    intro _; rw [sigmaTermCode_bvar]
    exact scopeVar _ _ (lt_of_lt_of_le hz le_self_add)
  | fvar x =>
    intro hb; rw [sigmaTermCode_fvar]
    have hx : x<m := freeBoundOfMem hb (by simp)
    exact scopeVar _ _ (by simpa [add_comm] using add_lt_add_left hx n)
  | func k f v hf hv ih =>
    intro hb
    rcases isFunc_iff_LOR.mp hf with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; change ScopeT (n+m) (sigmaTermCode n (^func 0 (zeroIndex : V) 0))
      rw [← qqZero_eq_qqFunc,sigmaTermCode_zero]; exact scopeZero _
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh
      subst v; change ScopeT (n+m) (sigmaTermCode n (^func 0 (oneIndex : V) 0))
      rw [← qqOne_eq_qqFunc,sigmaTermCode_one]; exact scopeSucc hasZero (scopeZero _)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha := ih 0 (by norm_num : (0:V)<2) (freeBoundNth hf hv.isUTerm (by norm_num : (0:V)<2) hb)
      have hb := ih 1 (by norm_num : (1:V)<2) (freeBoundNth hf hv.isUTerm (by norm_num : (1:V)<2) hb)
      have hab := IsUTermVec.mkSeq₂_iff.mp hv.isUTerm
      change ScopeT (n+m) (sigmaTermCode n (a ^+ b))
      rw [sigmaTermCode_add hab.1 hab.2]
      exact scopeAdd (hasTermTrace n _ hab.1) (hasTermTrace n _ hab.2) (by simpa using ha) (by simpa using hb)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have ha := ih 0 (by norm_num : (0:V)<2) (freeBoundNth hf hv.isUTerm (by norm_num : (0:V)<2) hb)
      have hb := ih 1 (by norm_num : (1:V)<2) (freeBoundNth hf hv.isUTerm (by norm_num : (1:V)<2) hb)
      have hab := IsUTermVec.mkSeq₂_iff.mp hv.isUTerm
      change ScopeT (n+m) (sigmaTermCode n (a ^* b))
      rw [sigmaTermCode_mul hab.1 hab.2]
      exact scopeMul (hasTermTrace n _ hab.1) (hasTermTrace n _ hab.2) (by simpa using ha) (by simpa using hb)
end PeanisBridge.TraceTermScope

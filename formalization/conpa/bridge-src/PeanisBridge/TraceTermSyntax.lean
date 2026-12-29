import PeanisBridge.TraceSyntaxRules

namespace PeanisBridge.TraceTermSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Arithmetic (isFunc_iff_LOR zeroIndex oneIndex addIndex mulIndex quote_func_zero quote_func_one quote_func_add quote_func_mul qqAdd qqMul qqZero_eq_qqFunc qqOne_eq_qqFunc)
open PeanisBridge.TraceHasAtom PeanisBridge.TraceSyntaxRules PeanisBridge.TraceModelRelation
open PeanisBridge.InverseTermCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem hasVar (n : V) : HasAtom 2 (forkV 0 n) := by
  have h := hasUnary 4 0 2 (p_v (.slot 0)) n (hasNumTrace n) (by rfl)
  simpa [p_v,codeModel,Peanis.push,forkV] using h

theorem hasZero : HasAtom (2:V) (forkV 1 0 : V) := by
  have h := hasNullary (V:=V) 5 2 p_zero (by rfl)
  simpa [p_zero,codeModel,forkV] using h

theorem hasSucc {a : V} (ha : HasAtom 2 a) : HasAtom 2 (forkV 2 a) := by
  have h := hasUnary 6 2 2 (p_succ (.slot 0)) a ha (by rfl)
  simpa [p_succ,codeModel,Peanis.push,forkV] using h

theorem hasAdd {a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) : HasAtom 2 (forkV 3 (forkV a b)) := by
  have h := hasBinary 7 2 2 2 (p_add (.slot 1) (.slot 0)) a b ha hb (by rfl)
  simpa [p_add,codeModel,Peanis.push,forkV] using h

theorem hasMul {a b : V} (ha : HasAtom 2 a) (hb : HasAtom 2 b) : HasAtom 2 (forkV 4 (forkV a b)) := by
  have h := hasBinary 8 2 2 2 (p_mul (.slot 1) (.slot 0)) a b ha hb (by rfl)
  simpa [p_mul,codeModel,Peanis.push,forkV] using h

/-- All model-internal arithmetic term codes produce the actual Peanis
    term-sort Horn atom in a numerical prefix, even for nonstandard terms. -/
theorem hasTermTrace (n t : V) (ht : IsUTerm ℒₒᵣ t) : HasAtom 2 (sigmaTermCode n t) := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => rw [sigmaTermCode_bvar]; exact hasVar z
  | fvar x => rw [sigmaTermCode_fvar]; exact hasVar (n+x)
  | func k f v hf hv ih =>
    rcases isFunc_iff_LOR.mp hf with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh.symm
      subst v
      change HasAtom 2 (sigmaTermCode n (^func 0 (zeroIndex : V) 0))
      rw [← qqZero_eq_qqFunc, sigmaTermCode_zero]
      exact hasZero
    · have hv0 : v=0 := len_zero_iff_eq_nil.mp hv.lh.symm
      subst v
      change HasAtom 2 (sigmaTermCode n (^func 0 (oneIndex : V) 0))
      rw [← qqOne_eq_qqFunc, sigmaTermCode_one]
      exact hasSucc hasZero
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
      have ha := ih 0 (by norm_num : (0:V)<2)
      have hb := ih 1 (by norm_num : (1:V)<2)
      have hab := IsUTermVec.mkSeq₂_iff.mp hv
      change HasAtom 2 (sigmaTermCode n (a ^+ b))
      rw [sigmaTermCode_add hab.1 hab.2]
      exact hasAdd (by simpa using ha) (by simpa using hb)
    · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
      have ha := ih 0 (by norm_num : (0:V)<2)
      have hb := ih 1 (by norm_num : (1:V)<2)
      have hab := IsUTermVec.mkSeq₂_iff.mp hv
      change HasAtom 2 (sigmaTermCode n (a ^* b))
      rw [sigmaTermCode_mul hab.1 hab.2]
      exact hasMul (by simpa using ha) (by simpa using hb)
end PeanisBridge.TraceTermSyntax

import PeanisBridge.TraceClosureCode

namespace PeanisBridge.TraceGenEmpty
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanisBridge.TraceHasAtom PeanisBridge.TraceActualAtoms PeanisBridge.TraceModelRelation PeanisBridge.TracePAFormula PeanisBridge.TraceClosureCode PeanisBridge.InverseTermCode PeanisBridge.InverseFormulaCode
open Peanis.Self.FirstOrderTrace Peanis.Self.Symbolic
open Peanis.Self (Code Atom Clause)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem paMode : HasAtom (1:V) 0 := by
  have h := actualNullary (V:=V) 2 (r_isM p_pa) (by rfl)
  simpa [r_isM,p_pa,Peanis.Self.Atom.key,codeModel,forkV] using h

theorem emptyCtx : HasAtom (6:V) 0 := by
  have h := actualNullary (V:=V) 35 (r_isG p_nil) (by rfl)
  simpa [r_isG,p_nil,Peanis.Self.Atom.key,codeModel,forkV] using h

theorem upNSort : HasAtom (7:V) 0 := by
  have h := actualNullary (V:=V) 37 (r_isS p_upN) (by rfl)
  simpa [r_isS,p_upN,Peanis.Self.Atom.key,codeModel,forkV] using h

theorem mapEmptyUp : HasAtom (17:V) 0 := by
  have h := actualUnary 97 (r_isS (.slot 0)) (r_mapCtx (.slot 0) p_nil p_nil) (0:V)
    (by simpa [r_isS,Peanis.Self.Atom.key,codeModel,Peanis.push] using upNSort) (by rfl)
  simpa [r_mapCtx,p_nil,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

theorem genSort {d : V} (hd : HasAtom 5 d) : HasAtom 5 (forkV 6 d) := by
  have h := actualUnary 28 (r_isD (.slot 0)) (r_isD (p_genN (.slot 0))) d
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd) (by rfl)
  simpa [r_isD,p_genN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

def PAEmptyChecks (p d : V) : Prop := HasAtom 26 (forkV 0 (forkV p d))
instance paEmptyChecksDefinable : 𝚺ᴬ₁-Relation (PAEmptyChecks : V→V→Prop) := by
  unfold PAEmptyChecks forkV; definability

theorem genEmptyChecks {p d : V} (hp : HasAtom 3 p) (hd : HasAtom 5 d)
    (hc : PAEmptyChecks p d) : PAEmptyChecks (forkV 4 p) (forkV 6 d) := by
  have h := actualSevenFive 113 (r_isM (.slot 4)) (r_isG (.slot 3)) (r_isF (.slot 2)) (r_isD (.slot 1))
    (r_isG (.slot 0)) (r_mapCtx p_upN (.slot 3) (.slot 0)) (r_checks (.slot 4) (.slot 0) (.slot 2) (.slot 1))
    (r_checks (.slot 4) (.slot 3) (p_allN (.slot 2)) (p_genN (.slot 1))) (0:V) 0 p d 0
    (by simpa [r_isM,Peanis.Self.Atom.key,codeModel,Peanis.push] using (paMode (V:=V)))
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using (emptyCtx (V:=V)))
    (by simpa [r_isF,Peanis.Self.Atom.key,codeModel,Peanis.push] using hp)
    (by simpa [r_isD,Peanis.Self.Atom.key,codeModel,Peanis.push] using hd)
    (by simpa [r_isG,Peanis.Self.Atom.key,codeModel,Peanis.push] using (emptyCtx (V:=V)))
    (by simpa [r_mapCtx,p_upN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using (mapEmptyUp (V:=V)))
    (by simpa [PAEmptyChecks,r_checks,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using hc) (by rfl)
  simpa [PAEmptyChecks,r_checks,p_allN,p_genN,Peanis.Self.Atom.key,codeModel,Peanis.push,forkV] using h

def genBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y=s”
  succ := .mkSigma “y z i s. y=(6+z)*(6+z)+6”
noncomputable def genConstruction : PR.Construction V genBlueprint where
  zero v := v 0
  succ _ _ z := forkV 6 z
  zero_defined := .mk fun v=>by simp [genBlueprint]
  succ_defined := .mk fun v=>by simp [genBlueprint,forkV]
noncomputable def iterGen (d k : V) : V := genConstruction.result ![d] k
noncomputable def iterGenGraph : 𝚺ᴬ₁.Semisentence 3 := genBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])
instance iterGen.defined : 𝚺ᴬ₁-Function₂ (iterGen : V→V→V) via iterGenGraph := .mk fun v=>by
  simp [iterGenGraph,iterGen,genConstruction.result_defined_iff,Matrix.constant_eq_singleton]
instance iterGen.definable : 𝚺ᴬ₁-Function₂ (iterGen : V→V→V) := iterGen.defined.to_definable
@[simp] theorem iterGen_zero (d : V) : iterGen d 0=d := by simp [iterGen,genConstruction]
@[simp] theorem iterGen_succ (d k : V) : iterGen d (k+1)=forkV 6 (iterGen d k) := by simp [iterGen,genConstruction]

def PAEmptyValid (p d : V) : Prop := PAForm p ∧ HasAtom 5 d ∧ PAEmptyChecks p d
instance paEmptyValidDefinable : 𝚺ᴬ₁-Relation (PAEmptyValid : V→V→Prop) := by unfold PAEmptyValid; definability

theorem iterGenValid {p d : V} (h : PAEmptyValid p d) (k : V) :
    PAEmptyValid (iterAll p k) (iterGen d k) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using h
  | succ k ih =>
    rw [iterAll_succ,iterGen_succ]
    exact ⟨paAll ih.1,genSort ih.2.1,genEmptyChecks ih.1.1 ih.2.1 ih.2.2⟩

end PeanisBridge.TraceGenEmpty

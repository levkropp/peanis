import Peanis.Conservation.Forcing

/- Reification turns proof values into actual PA certificates for arithmetic
   formulas. Reflection runs in the opposite direction, including in negative
   positions such as the premise of an implication. -/
namespace Peanis.Conservation
set_option backward.match.sparseCases false

variable {Γ : List Form}

def bridge (p : Form) (ar : p.arith) (e : Val) (Γ : List Form) :
    Bridge (Real Γ e p) (Box Γ (ground e p)) :=
  match p with
  | .bot => ⟨id, id⟩
  | .eq .. => ⟨id, id⟩
  | .mem .. => ⟨id, id⟩
  | .allS _ => nomatch ar
  | .imp a b =>
    ⟨fun f => Box.intro (groundFO e a) fun Δ τ h x =>
      let inp := (bridge a (parts ar).1 _ Δ).back (Box.cast (groundMove e a τ) x)
      let out := (bridge b (parts ar).2 _ Δ).forth (f Δ τ h inp)
      Box.cast (groundMove e b τ).symm out,
     fun d Δ τ h x =>
      let f := Box.cast (groundMove e (.imp a b) τ) (Box.move d h)
      let inp := (bridge a (parts ar).1 _ Δ).forth x
      (bridge b (parts ar).2 _ Δ).back (Box.app (groundFO _ a) f inp)⟩
  | .allN a =>
    ⟨fun f => Box.gen fun Δ τ h t =>
      let x := (bridge a ar _ Δ).forth (f Δ τ h t)
      Box.cast (groundBind e a τ t).symm x,
     fun d Δ τ h t =>
      let x := Box.spec (foSub (groundFO e.lift a) τ.liftN) t (Box.move d h)
      (bridge a ar _ Δ).back (Box.cast (groundBind e a τ t) x)⟩

theorem indAr {p : Form} (ar : p.arith) : p.inductionAx.arith :=
  both ((arMove p (inst .zero)).trans ar) (both (both ar ((arMove p inc).trans ar)) ar)

theorem groundInd (e : Val) (p : Form) :
    ground e p.inductionAx = (ground e.lift p).inductionAx := by
  have base : ground e (p.atN .zero) = (ground e.lift p).atN .zero :=
    ((groundPull e p (inst .zero)).trans (groundSame (Val.pullInst e .zero) p)).trans
      ((groundMove e.lift p (inst .zero)).trans (groundSame (Val.moveInst e .zero) p)).symm
  have step : ground e.lift p.step = (ground e.lift p).step :=
    ((groundPull e.lift p inc).trans (groundSame (Val.pullInc e) p)).trans
      (groundMove e.lift p inc).symm
  change Form.imp (ground e (p.atN .zero))
    (.imp (.allN (.imp (ground e.lift p) (ground e.lift p.step))) (.allN (ground e.lift p))) = _
  rw [base, step]
  rfl

def Real.ind (e : Val) (p : Form) (ar : p.arith) : Real Γ e p.inductionAx :=
  (bridge _ (indAr ar) e Γ).back
    (Box.cast (groundInd e p).symm (.ind _ (groundFO _ _)))

def Real.law (l : Law) (e : Val) : Real Γ e l.claim :=
  match l with
  | .refl t => Box.law (.refl (t.sub e.num))
  | .nonzero t => (bridge (Law.nonzero t).claim rfl e Γ).back
      (.law (.nonzero (t.sub e.num)))
  | .injective t u => (bridge (Law.injective t u).claim rfl e Γ).back
      (.law (.injective (t.sub e.num) (u.sub e.num)))
  | .addZero t => Box.law (.addZero (t.sub e.num))
  | .addSucc t u => Box.law (.addSucc (t.sub e.num) (u.sub e.num))
  | .mulZero t => Box.law (.mulZero (t.sub e.num))
  | .mulSucc t u => Box.law (.mulSucc (t.sub e.num) (u.sub e.num))

def Box.iffRefl (p : Form) (fo : p.firstOrder) : Box Γ (Form.iff p p) :=
  let ok : (Form.imp p p).firstOrder := both fo fo
  Box.intro (both ok (both ok rfl)) fun Δ τ _ k =>
    let eq : Box Δ (.imp (p.sub τ) (p.sub τ)) :=
      .intro (foSub fo τ) (fun _ _ _ d => d)
    Box.app (foSub ok τ) (Box.app (foSub ok τ) k eq) eq

def specification (p : Form) := Form.allN (Form.iff (.mem (.var 0) 0) p.upS)

theorem specAr {p : Form} (ar : p.arith) : (specification p).arith :=
  have h : p.upS.arith := (arMove p { set := Nat.succ }).trans ar
  both (both (both rfl h) (both (both h rfl) rfl)) rfl

/-- If the new set is represented by the arithmetic body itself, both sides
    of its defining equivalence become literally the same formula. -/
theorem groundSpec (e : Val) (p : Form) :
    let x := ground e.lift p
    ground (e.bindSet x (groundFO _ _)) (specification p) = .allN (.iff x x) := by
  let x := ground e.lift p
  let f := (e.bindSet x (groundFO _ _)).lift
  have lhs : ground f (.mem (.var 0) 0) = x :=
    (openFresh x unitSub).trans ((formExt x liftId).trans (formId x))
  have h : Val.Same (f.pull { set := Nat.succ }) e.lift := ⟨fun _ => rfl, fun _ => rfl⟩
  have rhs : ground f p.upS = x := (groundPull f p _).trans (groundSame h p)
  exact congrArg Form.allN (binary Form.iff lhs rhs)

def Real.comp (e : Val) (p : Form) (ar : p.arith) : Real Γ e p.comprehension :=
  fun Δ τ _ reject =>
    let f := e.move τ
    let x := ground f.lift p
    let ok := groundFO f.lift p
    let spec : Box Δ (.allN (.iff x x)) := Box.gen fun _ σ _ t =>
      Box.iffRefl _ (foSub (foSub ok σ.liftN) (inst t))
    let body := (bridge _ (specAr ar) _ Δ).back (Box.cast (groundSpec f p).symm spec)
    Real.apply (e := f.bindSet x ok) (specification p) .bot
      (Real.atSet (specification p).neg reject x ok) body

end Peanis.Conservation

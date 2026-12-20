import Peanis.Conservation.Logic

/- Executable elimination of set reasoning from arithmetic conclusions.
   Evaluate a checked source tree in the proof-relevant PA model, then reify.
   All branches are total and the output carries its checker equation. -/
namespace Peanis.Conservation
set_option backward.match.sparseCases false

def History (Γ Δ : List Form) (e : Val) := ∀ a ∈ Γ, Real Δ e a

variable {Γ Δ Ξ : List Form} {e f : Val} {σ : Sub} {p q : Form}

def castReal (eq : p = q) (x : Real Δ e p) : Real Δ e q := eq ▸ x

def History.move (ctx : History Γ Δ e) (h : Ext Δ Ξ σ) :
    History Γ Ξ (e.move σ) :=
  fun a ha => Real.move a (ctx a ha) h

def History.cons (ctx : History Γ Δ e) (x : Real Δ e p) :
    History (p :: Γ) Δ e :=
  fun a ha =>
    if he : p = a then castReal he x
    else ctx a (by cases ha with
      | head => exact False.elim (he rfl)
      | tail _ h => exact h)

/-- Recover the original assumption computationally. No choice from a
    propositional existence proof is required. -/
private def preimage (g : Form → Form) (a : Form) (xs : List Form)
    (ha : a ∈ xs.map g) : {p : Form // p ∈ xs ∧ g p = a} :=
  match xs with
  | [] => nomatch ha
  | p :: ps =>
    if he : g p = a then ⟨p, .head _, he⟩
    else
      let tail : a ∈ ps.map g := by
        change a ∈ g p :: ps.map g at ha
        cases ha with
        | head => exact False.elim (he rfl)
        | tail _ h => exact h
      let r := preimage g a ps tail
      ⟨r.val, .tail _ r.property.1, r.property.2⟩

def History.map (ctx : History Γ Δ e) (g : Form → Form)
    (k : ∀ p, Real Δ e p → Real Δ f (g p)) : History (Γ.map g) Δ f :=
  fun a ha =>
    let r := preimage g a Γ ha
    castReal r.property.2 (k r.val (ctx r.val r.property.1))

def History.bind (ctx : History Γ Δ e) (t : Term) :
    History (Γ.map Form.upN) Δ (e.bind t) :=
  ctx.map Form.upN fun a x => (Real.convert a shift _ _ (Val.pullUp e t)).back x

def History.bindSet (ctx : History Γ Δ e) (p : Form) (fo : p.firstOrder) :
    History (Γ.map Form.upS) Δ (e.bindSet p fo) :=
  ctx.map Form.upS fun a x =>
    (Real.convert a {set := Nat.succ} _ _ (Val.pullUpSet e p fo)).back x

def evaluate {Γ Δ : List Form} {e : Val} (d : Proof) (p : Form)
    (ok : check .aca0 Γ p d) (ctx : History Γ Δ e) : Real Δ e p :=
  match d with
  | .hole => nomatch ok
  | .hyp => ctx p (@of_decide_eq_true _ (decHyp p Γ) ok)
  | .law l => castReal (of_decide_eq_true ok).symm (Real.law l e)
  | .intro d => by
    cases p with
    | imp a b =>
      exact fun _ _ h x =>
        evaluate d b ok ((ctx.move h).cons (p := a) x)
    | _ => exact nomatch ok
  | .app a f x =>
    Real.apply a p (evaluate f (.imp a p) (parts (parts ok).1).2 ctx)
      (evaluate x a (parts ok).2 ctx)
  | .dne d => Real.stable p (evaluate d p.neg.neg ok ctx)
  | .genN d => by
    cases p with
    | allN a => exact fun _ _ h t => evaluate d a ok ((ctx.move h).bind t)
    | _ => exact nomatch ok
  | .genS d => by
    cases p with
    | allS a => exact fun _ _ h x fo => evaluate d a ok ((ctx.move h).bindSet x fo)
    | _ => exact nomatch ok
  | .specN a t d =>
    let z := evaluate d (.allN a) (parts ok).2 ctx
    castReal (of_decide_eq_true (parts (parts ok).1).2).symm
      ((Real.plug a e t).back (Real.atNum a z (t.sub e.num)))
  | .specS a i d =>
    let z := evaluate d (.allS a) (parts ok).2 ctx
    castReal (of_decide_eq_true (parts (parts ok).1).2).symm
      ((Real.plugSet a e i).back (Real.atSet a z (e.set i) (e.fo i)))
  | .subst r a b u d =>
    let eq := evaluate u (.eq a b) (parts (parts ok).1).2 ctx
    let arg := evaluate d (r.atN a) (parts ok).2 ctx
    castReal (of_decide_eq_true (parts (parts (parts ok).1).1).2).symm
      (Real.subst e r a b eq arg)
  | .ind a =>
    castReal (of_decide_eq_true (parts ok).2).symm (Real.ind e a (parts (parts ok).1).2)
  | .comp a =>
    castReal (of_decide_eq_true (parts ok).2).symm (Real.comp e a (parts (parts ok).1).2)

/-- Construct a PA certificate, without searching proof space. The hypotheses
    are exactly the source checker equation and first-order syntax. -/
def transform (p : Form) (d : Proof) (ok : accept .aca0 p d) (fo : p.firstOrder) :
    {r : Proof // accept .pa p r} :=
  let empty : History [] [] .initial := fun _ bad => nomatch bad
  let value := evaluate d p (parts ok).2 empty
  let closed := (bridge p (foAr fo) .initial []).forth value
  let out := (Box.cast (groundId p fo) closed).get
  ⟨out.val, both (both (parts (parts ok).1).1 fo) out.property⟩

def eliminate (p : Form) (d : Proof) : Option Proof :=
  if ok : accept .aca0 p d then
    if fo : p.firstOrder then
      if accept .pa p d then some d else some (transform p d ok fo).val
    else none
  else none

theorem correct {p : Form} {d r : Proof} (eq : eliminate p d = some r) :
    accept .aca0 p d ∧ p.firstOrder ∧ accept .pa p r := by
  unfold eliminate at eq
  split at eq
  · rename_i ok
    split at eq
    · rename_i fo
      split at eq
      · cases eq
        exact ⟨ok, fo, by assumption⟩
      · cases eq
        exact ⟨ok, fo, (transform p d ok fo).property⟩
    · contradiction
  · contradiction

theorem total (p : Form) (d : Proof) :
    accept .aca0 p d → p.firstOrder → (eliminate p d).isSome = true := by
  unfold eliminate
  split
  · split
    · split <;> exact fun _ _ => rfl
    · intro _ fo
      contradiction
  · intro ok
    contradiction

theorem complete (p : Form) (d : Proof) (ok : accept .aca0 p d) (fo : p.firstOrder) :
    ∃ r, eliminate p d = some r ∧ accept .pa p r := by
  have h := total p d ok fo
  cases hr : eliminate p d with
  | none => rw [hr] at h; exact nomatch h
  | some r => exact ⟨r, rfl, (correct hr).2.2⟩

end Peanis.Conservation

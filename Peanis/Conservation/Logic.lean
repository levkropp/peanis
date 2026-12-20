import Peanis.Conservation.Reification

/- Transport by *provable* equality is distinct from syntactic change of
   parameters. It must work even for motives with bound set variables. -/
namespace Peanis.Conservation
set_option genInjectivity false
set_option backward.match.sparseCases false

structure Related (Γ : List Form) (e f : Val) where
  num : ∀ i, Box Γ (.eq (e.num i) (f.num i))
  set : ∀ i, e.set i = f.set i

variable {Γ Δ : List Form} {e f : Val} {σ : Sub}

namespace Related

def sym (h : Related Γ e f) : Related Γ f e :=
  ⟨fun i => (h.num i).sym, fun i => (h.set i).symm⟩

def move (h : Related Γ e f) (g : Ext Γ Δ σ) : Related Δ (e.move σ) (f.move σ) :=
  ⟨fun i => (h.num i).move g, fun i => congrArg (Form.sub σ.liftN) (h.set i)⟩

def bind (h : Related Γ e f) (t : Term) : Related Γ (e.bind t) (f.bind t) :=
  ⟨fun i => match i with
    | 0 => Box.refl _
    | j+1 => h.num j, h.set⟩

def bindSet (h : Related Γ e f) (q : Form) (fo : q.firstOrder) :
    Related Γ (e.bindSet q fo) (f.bindSet q fo) :=
  ⟨h.num, fun i => by
    cases i with
    | zero => rfl
    | succ j => exact h.set j⟩

def atTerm (h : Related Γ e f) (t : Term) :
    Box Γ (.eq (t.sub e.num) (t.sub f.num)) :=
  match t with
  | .zero => Box.refl _
  | .var i => h.num i
  | .succ a => Box.congr (.succ (.var 0)) (atTerm h a)
  | .add a b => Box.binaryTerm Term.add (fun _ _ _ => rfl) (atTerm h a) (atTerm h b)
  | .mul a b => Box.binaryTerm Term.mul (fun _ _ _ => rfl) (atTerm h a) (atTerm h b)

def transport {Γ : List Form} {e f : Val} (p : Form)
    (h : Related Γ e f) (x : Real Γ e p) : Real Γ f p :=
  match p with
  | .bot => x
  | .eq a b => ((h.atTerm a).sym.trans x).trans (h.atTerm b)
  | .mem t i =>
    Box.cast (congrArg (fun q => Form.atN q (t.sub f.num)) (h.set i))
      (Box.subst _ (e.fo i) (h.atTerm t) x)
  | .imp a b => fun Δ τ g y =>
    transport b (h.move g) (x Δ τ g (transport a (h.move g).sym y))
  | .allN a => fun Δ τ g t => transport a ((h.move g).bind t) (x Δ τ g t)
  | .allS a => fun Δ τ g q fo => transport a ((h.move g).bindSet q fo) (x Δ τ g q fo)

end Related

namespace Real

def subst (e : Val) (p : Form) (a b : Term) (u : Real Γ e (.eq a b))
    (x : Real Γ e (p.atN a)) : Real Γ e (p.atN b) :=
  let rel : Related Γ (e.bind (a.sub e.num)) (e.bind (b.sub e.num)) :=
    ⟨fun i => match i with
      | 0 => u
      | _+1 => Box.refl _, fun _ => rfl⟩
  (plug p e b).back (rel.transport p ((plug p e a).forth x))

/-- Double negation is functorial even between different valuations. -/
def mapNN (p q : Form) (d : Real Γ e p.neg.neg)
    (k : ∀ Δ σ, Ext Γ Δ σ → Real Δ (e.move σ) p → Real Δ (f.move σ) q) :
    Real Γ f q.neg.neg :=
  fun Δ σ h deny => d Δ σ h (fun Ξ τ g x =>
    let z := k Ξ _ (h.trans g) (same p (Val.moveComp e σ τ) x)
    deny Ξ τ g (same q (Val.moveComp f σ τ).sym z))

private def arStable (p : Form) (ar : p.arith) (d : Real Γ e p.neg.neg) :
    Real Γ e p :=
  (bridge p ar e Γ).back
    (Box.dne ((bridge p.neg.neg (both (both ar rfl) rfl) e Γ).forth d))

/-- Eliminate object-level double negation. Only arithmetic leaves need
    a PA double-negation rule. No classical axiom in the host is invoked. -/
def stable {Γ : List Form} {e : Val} (p : Form) (d : Real Γ e p.neg.neg) :
    Real Γ e p :=
  match p with
  | .bot => arStable .bot rfl d
  | .eq a b => arStable (.eq a b) rfl d
  | .mem a i => arStable (.mem a i) rfl d
  | .imp a b => fun _ _ h x =>
    stable b (mapNN (.imp a b) b (move (Form.imp a b).neg.neg d h)
      (fun _ _ g v => apply a b v (move a x g)))
  | .allN a => fun _ σ h t =>
    stable a (mapNN (.allN a) a (move (Form.allN a).neg.neg d h)
      (fun _ τ _ v => same a (Val.moveBind (e.move σ) t τ).sym (atNum a v (t.sub τ.num))))
  | .allS a => fun _ σ h q fo =>
    stable a (mapNN (.allS a) a (move (Form.allS a).neg.neg d h)
      (fun _ τ _ v => same a (Val.moveBindSet (e.move σ) q fo τ).sym
        (atSet a v (q.sub τ.liftN) (foSub fo _))))

end Real
end Peanis.Conservation

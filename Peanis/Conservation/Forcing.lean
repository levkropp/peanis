import Peanis.Conservation.Valuation

/- A proof-relevant Kripke interpretation. Universal set quantification is
   instantiated by any first-order predicate in any future PA context. -/
namespace Peanis.Conservation
set_option genInjectivity false
set_option backward.match.sparseCases false

structure Bridge (A B : Type) where
  forth : A → B
  back : B → A

def Bridge.chain {A B C : Type} (f : Bridge A B) (g : Bridge B C) : Bridge A C :=
  ⟨fun x => g.forth (f.forth x), fun y => f.back (g.back y)⟩

def boxEq {Γ : List Form} {a b : Form} (h : a = b) : Bridge (Box Γ a) (Box Γ b) :=
  ⟨Box.cast h, Box.cast h.symm⟩

def Real (Γ : List Form) (e : Val) : Form → Type
  | .bot => Box Γ .bot
  | .eq a b => Box Γ (.eq (a.sub e.num) (b.sub e.num))
  | .mem t i => Box Γ ((e.set i).atN (t.sub e.num))
  | .imp a b =>
    ∀ Δ σ, Ext Γ Δ σ → Real Δ (e.move σ) a → Real Δ (e.move σ) b
  | .allN a =>
    ∀ Δ σ, Ext Γ Δ σ → ∀ t, Real Δ ((e.move σ).bind t) a
  | .allS a =>
    ∀ Δ σ, Ext Γ Δ σ → ∀ q (fo : q.firstOrder), Real Δ ((e.move σ).bindSet q fo) a

namespace Real
variable {Γ Δ : List Form} {e f : Val} {p q : Form} {σ : Sub}

def same {Γ : List Form} {e f : Val} (p : Form) (h : Val.Same e f) (d : Real Γ e p) : Real Γ f p :=
  match p with
  | .bot => d
  | .eq a b => Box.cast (binary Form.eq (termExt a h.num) (termExt b h.num)) d
  | .mem t i => Box.cast (binary Form.atN (h.set i) (termExt t h.num)) d
  | .imp a b => fun Δ τ g x =>
    same b (h.move τ) (d Δ τ g (same a (h.move τ).sym x))
  | .allN a => fun Δ τ g t => same a ((h.move τ).bind t) (d Δ τ g t)
  | .allS a => fun Δ τ g x fo => same a ((h.move τ).bindSet x fo) (d Δ τ g x fo)

def align (p : Form) (h : Val.Same e f) : Bridge (Real Γ e p) (Real Γ f p) :=
  ⟨same p h, same p h.sym⟩

def move (p : Form) (d : Real Γ e p) (h : Ext Γ Δ σ) : Real Δ (e.move σ) p :=
  match p with
  | .bot => Box.move (p := .bot) d h
  | .eq a b => Box.cast (groundMove e (.eq a b) σ) (Box.move d h)
  | .mem t i => Box.cast (groundMove e (.mem t i) σ) (Box.move d h)
  | .imp a b => fun Ξ τ g x =>
    same b (Val.moveComp e σ τ).sym (d Ξ _ (h.trans g) (same a (Val.moveComp e σ τ) x))
  | .allN a => fun Ξ τ g t =>
    same a ((Val.moveComp e σ τ).sym.bind t) (d Ξ _ (h.trans g) t)
  | .allS a => fun Ξ τ g x fo =>
    same a ((Val.moveComp e σ τ).sym.bindSet x fo) (d Ξ _ (h.trans g) x fo)

def apply (p q : Form) (d : Real Γ e (.imp p q)) (x : Real Γ e p) : Real Γ e q :=
  same q (Val.moveId e) (d Γ unitSub (.ident _) (same p (Val.moveId e).sym x))

def atNum (p : Form) (d : Real Γ e (.allN p)) (t : Term) : Real Γ (e.bind t) p :=
  same p ((Val.moveId e).bind t) (d Γ unitSub (.ident _) t)

def atSet (p : Form) (d : Real Γ e (.allS p)) (q : Form) (fo : q.firstOrder) :
    Real Γ (e.bindSet q fo) p :=
  same p ((Val.moveId e).bindSet q fo) (d Γ unitSub (.ident _) q fo)

/-- Pullback of a source substitution commutes with interpretation. -/
def convert {Γ : List Form} (p : Form) (σ : Sub) (e f : Val) (h : Val.Same (e.pull σ) f) :
    Bridge (Real Γ e (p.sub σ)) (Real Γ f p) :=
  match p with
  | .bot => ⟨id, id⟩
  | .eq a b => boxEq ((groundPull e (.eq a b) σ).trans (groundSame h _))
  | .mem t i => boxEq ((groundPull e (.mem t i) σ).trans (groundSame h _))
  | .imp a b =>
    ⟨fun d Δ τ g x =>
        let k := (Val.pullMove e σ τ).trans (h.move τ)
        (convert b σ _ _ k).forth (d Δ τ g ((convert a σ _ _ k).back x)),
     fun d Δ τ g x =>
        let k := (Val.pullMove e σ τ).trans (h.move τ)
        (convert b σ _ _ k).back (d Δ τ g ((convert a σ _ _ k).forth x))⟩
  | .allN a =>
    ⟨fun d Δ τ g t =>
        let k := (Val.pullBind (e.move τ) σ t).trans
          (((Val.pullMove e σ τ).trans (h.move τ)).bind t)
        (convert a σ.liftN _ _ k).forth (d Δ τ g t),
     fun d Δ τ g t =>
        let k := (Val.pullBind (e.move τ) σ t).trans
          (((Val.pullMove e σ τ).trans (h.move τ)).bind t)
        (convert a σ.liftN _ _ k).back (d Δ τ g t)⟩
  | .allS a =>
    ⟨fun d Δ τ g x fo =>
        let k := (Val.pullBindSet (e.move τ) σ x fo).trans
          (((Val.pullMove e σ τ).trans (h.move τ)).bindSet x fo)
        (convert a σ.liftS _ _ k).forth (d Δ τ g x fo),
     fun d Δ τ g x fo =>
        let k := (Val.pullBindSet (e.move τ) σ x fo).trans
          (((Val.pullMove e σ τ).trans (h.move τ)).bindSet x fo)
        (convert a σ.liftS _ _ k).back (d Δ τ g x fo)⟩

def plug (p : Form) (e : Val) (t : Term) :
    Bridge (Real Γ e (p.atN t)) (Real Γ (e.bind (t.sub e.num)) p) :=
  convert p (inst t) _ _ (Val.pullInst e t)

def plugSet (p : Form) (e : Val) (i : Nat) :
    Bridge (Real Γ e (p.atS i)) (Real Γ (e.bindSet (e.set i) (e.fo i)) p) :=
  convert p { set := push i id } _ _ (Val.pullSet e i)

end Real
end Peanis.Conservation

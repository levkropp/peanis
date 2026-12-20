import Peanis.Conservation.Substitution

/- Worlds are PA contexts. An extension may substitute arbitrary terms and add
   hypotheses. A boxed proof provides an actual checked PA derivation at *each*
   extension. This avoids assuming a completeness principle or a choice of proofs. -/
namespace Peanis.Conservation
set_option backward.match.sparseCases false

abbrev Ticket (Γ : List Form) (p : Form) := {d : Proof // check .pa Γ p d}

def Ext (Γ Δ : List Form) (σ : Sub) : Prop := ∀ p ∈ Γ, p.sub σ ∈ Δ

def Box (Γ : List Form) (p : Form) :=
  ∀ (Δ : List Form) (σ : Sub), Ext Γ Δ σ → Ticket Δ (p.sub σ)

variable {Γ Δ Ξ : List Form} {σ τ : Sub} {p q : Form} {a b c : Term}

theorem Ext.ident (Γ : List Form) : Ext Γ Γ unitSub := by
  intro p hp
  rw [formId]
  exact hp

theorem Ext.trans (h : Ext Γ Δ σ) (g : Ext Δ Ξ τ) : Ext Γ Ξ (compose σ τ) := by
  intro p hp
  rw [← formComp]
  exact g _ (h p hp)

theorem Ext.more (h : Ext Γ Δ σ) (a : Form) : Ext Γ (a :: Δ) σ :=
  fun p hp => List.Mem.tail _ (h p hp)

private theorem memberMap (f : Form → Form) (m : p ∈ Γ) : f p ∈ Γ.map f := by
  induction m with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem Ext.fresh (h : Ext Γ Δ σ) : Ext Γ (Δ.map Form.upN) (compose σ shift) := by
  intro p hp
  rw [← formComp]
  exact memberMap Form.upN (h p hp)

theorem foSub {p : Form} (fo : p.firstOrder) (σ : Sub) : (p.sub σ).firstOrder :=
  (foMove p σ).trans fo

def castTicket (eq : p = q) (d : Ticket Γ p) : Ticket Γ q := eq ▸ d

namespace Box

def cast (eq : p = q) (b : Box Γ p) : Box Γ q := eq ▸ b

def get (d : Box Γ p) : Ticket Γ p :=
  castTicket (formId p) (d Γ unitSub (.ident Γ))

def move (d : Box Γ p) (h : Ext Γ Δ σ) : Box Δ (p.sub σ) :=
  fun Ξ τ g => castTicket (formComp p σ τ).symm (d Ξ _ (h.trans g))

def hyp (h : p ∈ Γ) : Box Γ p :=
  fun _ _ g => ⟨.hyp, @decide_eq_true _ (decHyp _ _) (g _ h)⟩

def app (fo : p.firstOrder) (f : Box Γ (.imp p q)) (x : Box Γ p) : Box Γ q :=
  fun Δ σ h =>
    let d := f Δ σ h
    let e := x Δ σ h
    ⟨.app (p.sub σ) d.val e.val, both (both (foSub fo σ) d.property) e.property⟩

def intro (fo : p.firstOrder)
    (f : ∀ Δ σ, Ext Γ Δ σ → Box Δ (p.sub σ) → Box Δ (q.sub σ)) :
    Box Γ (.imp p q) :=
  fun _ σ h =>
    let d := (f _ σ (h.more (p.sub σ)) (hyp (.head _))).get
    ⟨.intro d.val, both (foSub fo σ) d.property⟩

def dne (d : Box Γ p.neg.neg) : Box Γ p :=
  fun Δ σ h => ⟨.dne (d Δ σ h).val, (d Δ σ h).property⟩

def spec (fo : p.firstOrder) (t : Term) (d : Box Γ (.allN p)) :
    Box Γ (p.atN t) :=
  fun Δ σ h =>
    let u := d Δ σ h
    castTicket (atMove p t σ).symm
      ⟨.specN (p.sub σ.liftN) (t.sub σ.num) u.val,
        both (both (foSub fo σ.liftN) (decide_eq_true rfl)) u.property⟩

def gen (f : ∀ Δ σ, Ext Γ Δ σ → ∀ t, Box Δ ((p.sub σ.liftN).atN t)) :
    Box Γ (.allN p) :=
  fun _ σ h =>
    let d := castTicket (openFresh p σ) (f _ _ h.fresh (.var 0)).get
    ⟨.genN d.val, d.property⟩

def subst (p : Form) (fo : p.firstOrder) (e : Box Γ (.eq a b)) (d : Box Γ (p.atN a)) :
    Box Γ (p.atN b) :=
  fun Δ σ h =>
    let u := e Δ σ h
    let v := castTicket (atMove p a σ) (d Δ σ h)
    castTicket (atMove p b σ).symm
      ⟨.subst (p.sub σ.liftN) (a.sub σ.num) (b.sub σ.num) u.val v.val,
        both (both (both (foSub fo σ.liftN) (decide_eq_true rfl)) u.property) v.property⟩

def ind (p : Form) (fo : p.firstOrder) : Box Γ p.inductionAx :=
  fun _ σ _ =>
    let ok := foSub fo σ.liftN
    castTicket (indMove p σ).symm
      ⟨.ind (p.sub σ.liftN), both (both ok (foAr ok)) (decide_eq_true rfl)⟩

def law (l : Law) : Box Γ l.claim := by
  intro Δ σ _
  cases l with
  | refl t => exact ⟨.law (.refl (t.sub σ.num)), decide_eq_true rfl⟩
  | nonzero t => exact ⟨.law (.nonzero (t.sub σ.num)), decide_eq_true rfl⟩
  | injective t u => exact ⟨.law (.injective (t.sub σ.num) (u.sub σ.num)), decide_eq_true rfl⟩
  | addZero t => exact ⟨.law (.addZero (t.sub σ.num)), decide_eq_true rfl⟩
  | addSucc t u => exact ⟨.law (.addSucc (t.sub σ.num) (u.sub σ.num)), decide_eq_true rfl⟩
  | mulZero t => exact ⟨.law (.mulZero (t.sub σ.num)), decide_eq_true rfl⟩
  | mulSucc t u => exact ⟨.law (.mulSucc (t.sub σ.num) (u.sub σ.num)), decide_eq_true rfl⟩

def refl (a : Term) : Box Γ (.eq a a) := law (.refl a)

def sym (h : Box Γ (.eq a b)) : Box Γ (.eq b a) :=
  let r := Form.eq (.var 0) a.up
  let e : ∀ t, r.atN t = .eq t a := fun t => congrArg (Form.eq t) (upDrop a t)
  cast (e b) (subst r rfl h (cast (e a).symm (refl a)))

def trans (h : Box Γ (.eq a b)) (k : Box Γ (.eq b c)) : Box Γ (.eq a c) :=
  let r := Form.eq a.up (.var 0)
  let e : ∀ t, r.atN t = .eq a t := fun t => congrArg (fun s => Form.eq s t) (upDrop a t)
  cast (e c) (subst r rfl k (cast (e b).symm h))

def congr (t : Term) (h : Box Γ (.eq a b)) :
    Box Γ (.eq (t.sub (inst a).num) (t.sub (inst b).num)) :=
  let x := t.sub (inst a).num
  let r := Form.eq x.up t
  let e : ∀ u, r.atN u = .eq x (t.sub (inst u).num) :=
    fun u => congrArg (fun z => Form.eq z (t.sub (inst u).num)) (upDrop x u)
  cast (e b) (subst r rfl h (cast (e a).symm (refl x)))

def binaryTerm (op : Term → Term → Term)
    (sub : ∀ x y t, (op x y).sub (inst t).num =
      op (x.sub (inst t).num) (y.sub (inst t).num))
    {x y : Term} (h : Box Γ (.eq a b)) (k : Box Γ (.eq x y)) :
    Box Γ (.eq (op a x) (op b y)) :=
  let l : ∀ t, (op (.var 0) x.up).sub (inst t).num = op t x :=
    fun t => (sub _ _ t).trans (congrArg (op t) (upDrop x t))
  let r : ∀ t, (op b.up (.var 0)).sub (inst t).num = op b t :=
    fun t => (sub _ _ t).trans (congrArg (fun s => op s t) (upDrop b t))
  trans (cast (binary Form.eq (l a) (l b)) (congr (op (.var 0) x.up) h))
    (cast (binary Form.eq (r x) (r y)) (congr (op b.up (.var 0)) k))

end Box
end Peanis.Conservation

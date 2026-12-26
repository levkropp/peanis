import Peanis
/-!
An independent Lean interpretation of the HOL pterm/pform/plaw/pcert specification.
Its constructors and equations have the order of model/peanisPaScript.sml.
It is not a second call to Peanis.check: the checker below runs on separate data.
-/
namespace HOLPA
set_option genInjectivity false
inductive Tm where
  | var (i : Nat) | zero | succ (a : Tm) | add (a b : Tm) | mul (a b : Tm)
  deriving DecidableEq, Repr
inductive Fm where
  | bot | eq (a b : Tm) | mem (a : Tm) (i : Nat)
  | imp (a b : Fm) | allN (p : Fm) | allS (p : Fm)
  deriving DecidableEq, Repr
inductive Ax where
  | refl (a : Tm) | injective (a b : Tm) | nonzero (a : Tm)
  | addZero (a : Tm) | addSucc (a b : Tm) | mulZero (a : Tm) | mulSucc (a b : Tm)
  deriving Repr
inductive Cert where
  | hole | hyp | law (l : Ax) | intro (d : Cert)
  | app (a : Fm) (f x : Cert) | dne (d : Cert) | genN (d : Cert) | genS (d : Cert)
  | specN (p : Fm) (t : Tm) (d : Cert) | specS (p : Fm) (i : Nat) (d : Cert)
  | subst (p : Fm) (a b : Tm) (e d : Cert) | ind (p : Fm) | comp (p : Fm)
  deriving Repr

def Tm.toLean : Tm → Peanis.Term
  | .var i => .var i | .zero => .zero | .succ a => .succ a.toLean
  | .add a b => .add a.toLean b.toLean | .mul a b => .mul a.toLean b.toLean
def Tm.ofLean : Peanis.Term → Tm
  | .var i => .var i | .zero => .zero | .succ a => .succ (ofLean a)
  | .add a b => .add (ofLean a) (ofLean b) | .mul a b => .mul (ofLean a) (ofLean b)
def Fm.toLean : Fm → Peanis.Form
  | .bot => .bot | .eq a b => .eq a.toLean b.toLean | .mem a i => .mem a.toLean i
  | .imp a b => .imp a.toLean b.toLean | .allN p => .allN p.toLean | .allS p => .allS p.toLean
def Fm.ofLean : Peanis.Form → Fm
  | .bot => .bot | .eq a b => .eq (Tm.ofLean a) (Tm.ofLean b)
  | .mem a i => .mem (Tm.ofLean a) i
  | .imp a b => .imp (ofLean a) (ofLean b)
  | .allN p => .allN (ofLean p) | .allS p => .allS (ofLean p)
def Ax.toLean : Ax → Peanis.Law
  | .refl a => .refl a.toLean | .injective a b => .injective a.toLean b.toLean
  | .nonzero a => .nonzero a.toLean | .addZero a => .addZero a.toLean
  | .addSucc a b => .addSucc a.toLean b.toLean | .mulZero a => .mulZero a.toLean
  | .mulSucc a b => .mulSucc a.toLean b.toLean
def Ax.ofLean : Peanis.Law → Ax
  | .refl a => .refl (Tm.ofLean a) | .injective a b => .injective (Tm.ofLean a) (Tm.ofLean b)
  | .nonzero a => .nonzero (Tm.ofLean a) | .addZero a => .addZero (Tm.ofLean a)
  | .addSucc a b => .addSucc (Tm.ofLean a) (Tm.ofLean b) | .mulZero a => .mulZero (Tm.ofLean a)
  | .mulSucc a b => .mulSucc (Tm.ofLean a) (Tm.ofLean b)
def Cert.toLean : Cert → Peanis.Proof
  | .hole => .hole | .hyp => .hyp | .law l => .law l.toLean | .intro d => .intro d.toLean
  | .app a f x => .app a.toLean f.toLean x.toLean | .dne d => .dne d.toLean
  | .genN d => .genN d.toLean | .genS d => .genS d.toLean
  | .specN p t d => .specN p.toLean t.toLean d.toLean
  | .specS p i d => .specS p.toLean i d.toLean
  | .subst p a b e d => .subst p.toLean a.toLean b.toLean e.toLean d.toLean
  | .ind p => .ind p.toLean | .comp p => .comp p.toLean
def Cert.ofLean : Peanis.Proof → Cert
  | .hole => .hole | .hyp => .hyp | .law l => .law (Ax.ofLean l) | .intro d => .intro (ofLean d)
  | .app a f x => .app (Fm.ofLean a) (ofLean f) (ofLean x) | .dne d => .dne (ofLean d)
  | .genN d => .genN (ofLean d) | .genS d => .genS (ofLean d)
  | .specN p t d => .specN (Fm.ofLean p) (Tm.ofLean t) (ofLean d)
  | .specS p i d => .specS (Fm.ofLean p) i (ofLean d)
  | .subst p a b e d => .subst (Fm.ofLean p) (Tm.ofLean a) (Tm.ofLean b) (ofLean e) (ofLean d)
  | .ind p => .ind (Fm.ofLean p) | .comp p => .comp (Fm.ofLean p)

theorem congrTwo {α β γ : Sort u} (f : α → β → γ) {a b : α} {c d : β}
    (h : a=b) (k : c=d) : f a c=f b d := by
  cases h
  cases k
  rfl

theorem congrThree {α β γ δ : Sort u} (f : α→β→γ→δ)
    {a b : α} {c d : β} {e g : γ} (h : a=b) (k : c=d) (l : e=g) :
    f a c e=f b d g := by cases h; cases k; cases l; rfl
theorem congrFive {α β γ δ ε ζ : Sort u} (f : α→β→γ→δ→ε→ζ)
    {a b : α} {c d : β} {e g : γ} {i j : δ} {k l : ε}
    (h₁ : a=b) (h₂ : c=d) (h₃ : e=g) (h₄ : i=j) (h₅ : k=l) :
    f a c e i k=f b d g j l := by cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; rfl

theorem Tm.roundtrip (t : Tm) : ofLean t.toLean = t := by
  induction t with
  | var | zero=>rfl
  | succ a ih=>exact congrArg Tm.succ ih
  | add a b ha hb=>exact congrTwo Tm.add ha hb
  | mul a b ha hb=>exact congrTwo Tm.mul ha hb
theorem Tm.roundtripLean (t : Peanis.Term) : (Tm.ofLean t).toLean = t := by
  induction t with
  | var | zero=>rfl
  | succ a ih=>exact congrArg Peanis.Term.succ ih
  | add a b ha hb=>exact congrTwo Peanis.Term.add ha hb
  | mul a b ha hb=>exact congrTwo Peanis.Term.mul ha hb
theorem Fm.roundtrip (p : Fm) : ofLean p.toLean = p := by
  induction p with
  | bot=>rfl
  | eq a b=>exact congrTwo Fm.eq (Tm.roundtrip a) (Tm.roundtrip b)
  | mem a i=>exact congrArg (fun x=>Fm.mem x i) (Tm.roundtrip a)
  | imp a b ha hb=>exact congrTwo Fm.imp ha hb
  | allN p ih=>exact congrArg Fm.allN ih
  | allS p ih=>exact congrArg Fm.allS ih
theorem Fm.roundtripLean (p : Peanis.Form) : (Fm.ofLean p).toLean = p := by
  induction p with
  | bot=>rfl
  | eq a b=>exact congrTwo Peanis.Form.eq (Tm.roundtripLean a) (Tm.roundtripLean b)
  | mem a i=>exact congrArg (fun x=>Peanis.Form.mem x i) (Tm.roundtripLean a)
  | imp a b ha hb=>exact congrTwo Peanis.Form.imp ha hb
  | allN p ih=>exact congrArg Peanis.Form.allN ih
  | allS p ih=>exact congrArg Peanis.Form.allS ih
theorem Ax.roundtrip (l : Ax) : ofLean l.toLean = l := by
  cases l with
  | refl a=>exact congrArg Ax.refl (Tm.roundtrip a)
  | injective a b=>exact congrTwo Ax.injective (Tm.roundtrip a) (Tm.roundtrip b)
  | nonzero a=>exact congrArg Ax.nonzero (Tm.roundtrip a)
  | addZero a=>exact congrArg Ax.addZero (Tm.roundtrip a)
  | addSucc a b=>exact congrTwo Ax.addSucc (Tm.roundtrip a) (Tm.roundtrip b)
  | mulZero a=>exact congrArg Ax.mulZero (Tm.roundtrip a)
  | mulSucc a b=>exact congrTwo Ax.mulSucc (Tm.roundtrip a) (Tm.roundtrip b)
theorem Ax.roundtripLean (l : Peanis.Law) : (Ax.ofLean l).toLean = l := by
  cases l with
  | refl a=>exact congrArg Peanis.Law.refl (Tm.roundtripLean a)
  | injective a b=>exact congrTwo Peanis.Law.injective (Tm.roundtripLean a) (Tm.roundtripLean b)
  | nonzero a=>exact congrArg Peanis.Law.nonzero (Tm.roundtripLean a)
  | addZero a=>exact congrArg Peanis.Law.addZero (Tm.roundtripLean a)
  | addSucc a b=>exact congrTwo Peanis.Law.addSucc (Tm.roundtripLean a) (Tm.roundtripLean b)
  | mulZero a=>exact congrArg Peanis.Law.mulZero (Tm.roundtripLean a)
  | mulSucc a b=>exact congrTwo Peanis.Law.mulSucc (Tm.roundtripLean a) (Tm.roundtripLean b)
theorem Cert.roundtrip (d : Cert) : ofLean d.toLean = d := by
  induction d with
  | hole | hyp=>rfl
  | law l=>exact congrArg Cert.law (Ax.roundtrip l)
  | intro d ih=>exact congrArg Cert.intro ih
  | app a f x hf hx=>exact congrThree Cert.app (Fm.roundtrip a) hf hx
  | dne d ih=>exact congrArg Cert.dne ih
  | genN d ih=>exact congrArg Cert.genN ih
  | genS d ih=>exact congrArg Cert.genS ih
  | specN p t d ih=>exact congrThree Cert.specN (Fm.roundtrip p) (Tm.roundtrip t) ih
  | specS p i d ih=>exact congrThree Cert.specS (Fm.roundtrip p) rfl ih
  | subst p a b e d he hd=>exact congrFive Cert.subst (Fm.roundtrip p) (Tm.roundtrip a) (Tm.roundtrip b) he hd
  | ind p=>exact congrArg Cert.ind (Fm.roundtrip p)
  | comp p=>exact congrArg Cert.comp (Fm.roundtrip p)
theorem Cert.roundtripLean (d : Peanis.Proof) : (Cert.ofLean d).toLean = d := by
  induction d with
  | hole | hyp=>rfl
  | law l=>exact congrArg Peanis.Proof.law (Ax.roundtripLean l)
  | intro d ih=>exact congrArg Peanis.Proof.intro ih
  | app a f x hf hx=>exact congrThree Peanis.Proof.app (Fm.roundtripLean a) hf hx
  | dne d ih=>exact congrArg Peanis.Proof.dne ih
  | genN d ih=>exact congrArg Peanis.Proof.genN ih
  | genS d ih=>exact congrArg Peanis.Proof.genS ih
  | specN p t d ih=>exact congrThree Peanis.Proof.specN (Fm.roundtripLean p) (Tm.roundtripLean t) ih
  | specS p i d ih=>exact congrThree Peanis.Proof.specS (Fm.roundtripLean p) rfl ih
  | subst p a b e d he hd=>exact congrFive Peanis.Proof.subst (Fm.roundtripLean p) (Tm.roundtripLean a) (Tm.roundtripLean b) he hd
  | ind p=>exact congrArg Peanis.Proof.ind (Fm.roundtripLean p)
  | comp p=>exact congrArg Peanis.Proof.comp (Fm.roundtripLean p)
theorem Fm.toLean_inj {p q : Fm} (h : p.toLean = q.toLean) : p = q :=
  (Fm.roundtrip p).symm.trans ((congrArg Fm.ofLean h).trans (Fm.roundtrip q))

/-- HOL's ts, tup, liftN/liftS and fs, using natural successor cases for
    the HOL if i=0 / predecessor definitions. -/
def ts (t : Tm) (s : Nat → Tm) : Tm :=
  match t with
  | .var i => s i | .zero => .zero | .succ a => .succ (ts a s)
  | .add a b => .add (ts a s) (ts b s) | .mul a b => .mul (ts a s) (ts b s)
def tup (t : Tm) := ts t (fun i => .var (i+1))
def liftN (s : Nat → Tm) : Nat → Tm
  | 0 => .var 0 | i+1 => tup (s i)
def liftS (s : Nat → Nat) : Nat → Nat
  | 0 => 0 | i+1 => s i + 1
def fs (p : Fm) (n : Nat → Tm) (s : Nat → Nat) : Fm :=
  match p with
  | .bot => .bot | .eq a b => .eq (ts a n) (ts b n) | .mem a i => .mem (ts a n) (s i)
  | .imp a b => .imp (fs a n s) (fs b n s) | .allN p => .allN (fs p (liftN n) s)
  | .allS p => .allS (fs p n (liftS s))
def atN (p : Fm) (t : Tm) := fs p (fun | 0 => t | i+1 => .var i) id
def upN (p : Fm) := fs p (fun i => .var (i+1)) id
def step (p : Fm) := fs p (fun | 0 => .succ (.var 0) | i+1 => .var (i+1)) id
def neg (p : Fm) := Fm.imp p .bot
def first : Fm → Bool
  | .bot | .eq .. => true | .mem .. | .allS .. => false
  | .imp a b => first a && first b | .allN p => first p
def arith : Fm → Bool
  | .bot | .eq .. | .mem .. => true | .allS .. => false
  | .imp a b => arith a && arith b | .allN p => arith p
def tscoped : Tm → Nat → Bool
  | .var i,n => decide (i<n) | .zero,_ => true | .succ a,n => tscoped a n
  | .add a b,n | .mul a b,n => tscoped a n && tscoped b n
def fscoped : Fm → Nat → Nat → Bool
  | .bot,_,_ => true | .eq a b,n,_ => tscoped a n && tscoped b n
  | .mem a i,n,s => tscoped a n && decide (i<s)
  | .imp a b,n,s => fscoped a n s && fscoped b n s
  | .allN p,n,s => fscoped p (n+1) s | .allS p,n,s => fscoped p n (s+1)
def claim : Ax → Fm
  | .refl a => .eq a a
  | .injective a b => .imp (.eq (.succ a) (.succ b)) (.eq a b)
  | .nonzero a => neg (.eq (.succ a) .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a (.succ b)) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a (.succ b)) (.add (.mul a b) a)
def inductionAx (p : Fm) := Fm.imp (atN p .zero) (.imp (.allN (.imp p (step p))) (.allN p))

theorem ts_exact (t : Tm) (s : Nat→Tm) (u : Nat→Peanis.Term)
    (h : ∀ i,(s i).toLean = u i) : (ts t s).toLean = t.toLean.sub u := by
  induction t with
  | var i=>exact h i
  | zero=>rfl
  | succ a ih=>exact congrArg Peanis.Term.succ ih
  | add a b ha hb=>exact congrTwo Peanis.Term.add ha hb
  | mul a b ha hb=>exact congrTwo Peanis.Term.mul ha hb
theorem tup_exact (t : Tm) : (tup t).toLean = t.toLean.up :=
  ts_exact t _ _ (fun _=>rfl)
theorem liftN_exact (n : Nat→Tm) (_s : Nat→Nat) (u : Peanis.Sub)
    (h : ∀ i,(n i).toLean=u.num i) (i : Nat) :
    (liftN n i).toLean = u.liftN.num i := by
  cases i with
  | zero=>rfl
  | succ i=>exact (tup_exact (n i)).trans (congrArg Peanis.Term.up (h i))
theorem liftS_exact (s : Nat→Nat) (u : Peanis.Sub) (h : ∀ i,s i=u.set i) (i : Nat) :
    liftS s i=u.liftS.set i := by
  cases i with
  | zero=>rfl
  | succ i=>exact congrArg (·+1) (h i)
theorem fs_exact (p : Fm) (n : Nat→Tm) (s : Nat→Nat) (u : Peanis.Sub)
    (hn : ∀ i,(n i).toLean=u.num i) (hs : ∀ i,s i=u.set i) :
    (fs p n s).toLean=p.toLean.sub u := by
  induction p generalizing n s u with
  | bot=>rfl
  | eq a b=>exact congrTwo Peanis.Form.eq (ts_exact a n _ hn) (ts_exact b n _ hn)
  | mem a i=>exact congrTwo Peanis.Form.mem (ts_exact a n _ hn) (hs i)
  | imp a b iha ihb=>exact congrTwo Peanis.Form.imp (iha n s u hn hs) (ihb n s u hn hs)
  | allN p ih=>exact congrArg Peanis.Form.allN (ih (liftN n) s u.liftN (liftN_exact n s u hn) hs)
  | allS p ih=>exact congrArg Peanis.Form.allS (ih n (liftS s) u.liftS hn (liftS_exact s u hs))
theorem atN_exact (p : Fm) (t : Tm) : (atN p t).toLean=p.toLean.atN t.toLean :=
  fs_exact p _ _ _ (fun i=>by cases i <;> rfl) (fun _=>rfl)
theorem upN_exact (p : Fm) : (upN p).toLean=p.toLean.upN :=
  fs_exact p _ _ _ (fun _=>rfl) (fun _=>rfl)
theorem step_exact (p : Fm) : (step p).toLean=p.toLean.step :=
  fs_exact p _ _ _ (fun i=>by cases i <;> rfl) (fun _=>rfl)
theorem neg_exact (p : Fm) : (neg p).toLean=p.toLean.neg := rfl
theorem first_exact (p : Fm) : first p=p.toLean.firstOrder := by
  induction p with
  | bot | eq | mem | allS=>rfl
  | imp a b ha hb=>exact congrTwo Bool.and ha hb
  | allN p ih=>exact ih
theorem arith_exact (p : Fm) : arith p=p.toLean.arith := by
  induction p with
  | bot | eq | mem | allS=>rfl
  | imp a b ha hb=>exact congrTwo Bool.and ha hb
  | allN p ih=>exact ih
theorem tscoped_exact (t : Tm) (n : Nat) : tscoped t n=t.toLean.scoped n := by
  induction t with
  | var | zero=>rfl
  | succ a ih=>exact ih
  | add a b ha hb=>exact congrTwo Bool.and ha hb
  | mul a b ha hb=>exact congrTwo Bool.and ha hb
theorem fscoped_exact (p : Fm) (n s : Nat) : fscoped p n s=p.toLean.scoped n s := by
  induction p generalizing n s with
  | bot=>rfl
  | eq a b=>exact congrTwo Bool.and (tscoped_exact a n) (tscoped_exact b n)
  | mem a i=>exact congrArg (fun x=>x && decide (i<s)) (tscoped_exact a n)
  | imp a b ha hb=>exact congrTwo Bool.and (ha n s) (hb n s)
  | allN p ih=>exact ih (n+1) s
  | allS p ih=>exact ih n (s+1)
theorem claim_exact (l : Ax) : (claim l).toLean=l.toLean.claim := by cases l <;> rfl
theorem induction_exact (p : Fm) : (inductionAx p).toLean=p.toLean.inductionAx := by
  exact congrTwo Peanis.Form.imp (atN_exact p .zero)
    (congrArg (fun q=>Peanis.Form.imp q (.allN p.toLean))
      (congrArg Peanis.Form.allN (congrArg (Peanis.Form.imp p.toLean) (step_exact p))))

/-- Reflection of the actual HOL equality and context membership tests. -/
def decMem (p : Fm) : (g : List Fm) → Decidable (p∈g)
  | [] => .isFalse (fun h=>nomatch h)
  | q::qs =>
    if h:p=q then .isTrue (h.symm ▸ List.Mem.head _)
    else match decMem p qs with
    | .isTrue hq => .isTrue (List.Mem.tail _ hq)
    | .isFalse hq => .isFalse (fun hm=>by cases hm with | head => exact h rfl | tail _ ht => exact hq ht)
theorem decCongr {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) :
    @decide p dp = @decide q dq := by
  cases dp with
  | isTrue hp=>cases dq with
    | isTrue _=>rfl
    | isFalse hn=>exact False.elim (hn (h.mp hp))
  | isFalse hn=>cases dq with
    | isTrue hp=>exact False.elim (hn (h.mpr hp))
    | isFalse _=>rfl
theorem eq_exact (p q : Fm) : decide (p=q)=decide (p.toLean=q.toLean) :=
  decCongr _ _ (Iff.intro (fun h=>congrArg Fm.toLean h) (fun h=>Fm.toLean_inj h))
theorem memConsSplit {α : Type} {p q : α} {g : List α} :
    p∈q::g ↔ p=q ∨ p∈g := by
  constructor
  · intro h; cases h with
    | head=>exact Or.inl rfl
    | tail _ ht=>exact Or.inr ht
  · intro h; cases h with
    | inl e=>exact e.symm ▸ List.Mem.head _
    | inr ht=>exact List.Mem.tail _ ht
theorem mem_exact (p : Fm) (g : List Fm) : p∈g ↔ p.toLean∈g.map Fm.toLean := by
  induction g with
  | nil=>
    constructor
    · intro h; nomatch h
    · intro h; nomatch h
  | cons q g ih=>
    constructor
    · intro h
      apply memConsSplit.mpr
      cases memConsSplit.mp h with
      | inl e=>exact Or.inl (congrArg Fm.toLean e)
      | inr ht=>exact Or.inr (ih.mp ht)
    · intro h
      apply memConsSplit.mpr
      cases memConsSplit.mp h with
      | inl e=>exact Or.inl (Fm.toLean_inj e)
      | inr ht=>exact Or.inr (ih.mpr ht)
theorem hyp_exact (p : Fm) (g : List Fm) :
    @decide (p∈g) (decMem p g)=@decide (p.toLean∈g.map Fm.toLean) (Peanis.decHyp p.toLean (g.map Fm.toLean)) :=
  decCongr _ _ (mem_exact p g)

-- BEGIN GENERATED CHECK RULES (spec/check-rules.json)
def check (d : Cert) (g : List Fm) (goal : Fm) : Bool :=
  match d with
  | .hole => false
  | .hyp => @decide _ (decMem goal g)
  | .law l => decide (goal=(claim l))
  | .intro d => match goal with
    | .imp a b => first a && check d (a::g) b
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => first a && check f g (.imp a goal) && check x g a
  | .dne d => check d g (neg (neg goal))
  | .genN d => match goal with
    | .allN p => check d (g.map upN) p
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => false
  | .specN p t d => first p && decide (goal=(atN p t)) && check d g (.allN p)
  | .specS p i d => false
  | .subst p a b e d => first p && decide (goal=(atN p b)) && check e g (.eq a b) && check d g (atN p a)
  | .ind p => first p && arith p && decide (goal=(inductionAx p))
  | .comp p => false
termination_by structural d
def accept (goal : Fm) (d : Cert) : Bool := fscoped goal 0 0 && first goal && check d [] goal
-- END GENERATED CHECK RULES
theorem context_up_exact (g : List Fm) :
    (g.map upN).map Fm.toLean = (g.map Fm.toLean).map Peanis.Form.upN := by
  induction g with
  | nil=>rfl
  | cons p g ih=>exact congrTwo List.cons (upN_exact p) ih
theorem and3Eq {a b c x y z : Bool} (h:a=x) (k:b=y) (l:c=z) :
    (a&&b&&c)=(x&&y&&z) := by cases h; cases k; cases l; rfl
theorem and4Eq {a b c d x y z w : Bool} (h:a=x) (k:b=y) (l:c=z) (m:d=w) :
    (a&&b&&c&&d)=(x&&y&&z&&w) := by cases h; cases k; cases l; cases m; rfl
theorem check_exact (d : Cert) (g : List Fm) (goal : Fm) :
    check d g goal = Peanis.check .pa (g.map Fm.toLean) goal.toLean d.toLean := by
  induction d generalizing g goal with
  | hole | specS | comp=>rfl
  | hyp=>exact hyp_exact goal g
  | law l=>exact (eq_exact goal (claim l)).trans (congrArg (fun q=>decide (goal.toLean=q)) (claim_exact l))
  | intro d ih=>
    cases goal with
    | imp a b=>exact congrTwo Bool.and (first_exact a) (ih (a::g) b)
    | bot | eq | mem | allN | allS=>rfl
  | app a f x hf hx=>exact and3Eq (first_exact a) (hf g (.imp a goal)) (hx g a)
  | dne d ih=>
    exact (ih g (neg (neg goal))).trans
      (congrArg (fun p=>Peanis.check .pa (g.map Fm.toLean) p d.toLean)
        ((neg_exact (neg goal)).trans (congrArg Peanis.Form.neg (neg_exact goal))))
  | genN d ih=>
    cases goal with
    | allN p=>
      exact (ih (g.map upN) p).trans
        (congrArg (fun ctx=>Peanis.check .pa ctx p.toLean d.toLean) (context_up_exact g))
    | bot | eq | mem | imp | allS=>rfl
  | genS d ih=>cases goal <;> rfl
  | specN p t d ih=>
    have e := (eq_exact goal (atN p t)).trans
      (congrArg (fun q=>decide (goal.toLean=q)) (atN_exact p t))
    exact and3Eq (first_exact p) e (ih g (.allN p))
  | subst p a b e d he hd=>
    have eB := (eq_exact goal (atN p b)).trans
      (congrArg (fun q=>decide (goal.toLean=q)) (atN_exact p b))
    have eA := (hd g (atN p a)).trans
      (congrArg (fun q=>Peanis.check .pa (g.map Fm.toLean) q d.toLean) (atN_exact p a))
    exact and4Eq (first_exact p) eB (he g (.eq a b)) eA
  | ind p=>
    have e := (eq_exact goal (inductionAx p)).trans
      (congrArg (fun q=>decide (goal.toLean=q)) (induction_exact p))
    exact and3Eq (first_exact p) (arith_exact p) e
theorem accept_exact (p : Fm) (d : Cert) :
    accept p d=Peanis.accept .pa p.toLean d.toLean :=
  and3Eq (fscoped_exact p 0 0) (first_exact p) (check_exact d [] p)
theorem acceptance_refinement (p : Peanis.Form) (d : Peanis.Proof) :
    accept (Fm.ofLean p) (Cert.ofLean d)=Peanis.accept .pa p d :=
  (accept_exact _ _).trans (congrTwo (Peanis.accept .pa) (Fm.roundtripLean p) (Cert.roundtripLean d))

#print axioms Tm.roundtrip
#print axioms Fm.roundtrip
#print axioms Cert.roundtripLean
#print axioms ts_exact
#print axioms fs_exact
#print axioms check_exact
#print axioms accept_exact
#print axioms acceptance_refinement
#print axioms eq_exact
#print axioms hyp_exact
#print axioms induction_exact
end HOLPA

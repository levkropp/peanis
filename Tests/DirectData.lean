import Peanis.Direct
namespace Tests.DirectData
open Peanis PeanisMeta.Direct

inductive Tree where
  | nat (n : Nat)
  | constant (t : Tag)
  | app (f a : Tree)
  deriving DecidableEq, Repr

def call (t : Tag) (args : List Tree) : Tree :=
  args.foldl Tree.app (.constant t)

def quoteTerm : Term → Tree
  | .var n => call .termVar [.nat n]
  | .zero => call .termZero []
  | .succ a => call .termSucc [quoteTerm a]
  | .add a b => call .termAdd [quoteTerm a,quoteTerm b]
  | .mul a b => call .termMul [quoteTerm a,quoteTerm b]
def quoteForm : Form → Tree
  | .bot => call .formBot []
  | .eq a b => call .formEq [quoteTerm a,quoteTerm b]
  | .mem a i => call .formMem [quoteTerm a,.nat i]
  | .imp a b => call .formImp [quoteForm a,quoteForm b]
  | .allN p => call .formAllN [quoteForm p]
  | .allS p => call .formAllS [quoteForm p]
def quoteLaw : Law → Tree
  | .refl a => call .lawRefl [quoteTerm a]
  | .injective a b => call .lawInjective [quoteTerm a,quoteTerm b]
  | .nonzero a => call .lawNonzero [quoteTerm a]
  | .addZero a => call .lawAddZero [quoteTerm a]
  | .addSucc a b => call .lawAddSucc [quoteTerm a,quoteTerm b]
  | .mulZero a => call .lawMulZero [quoteTerm a]
  | .mulSucc a b => call .lawMulSucc [quoteTerm a,quoteTerm b]
def quoteProof : Proof → Tree
  | .hole => call .proofHole []
  | .hyp => call .proofHyp []
  | .law l => call .proofLaw [quoteLaw l]
  | .intro d => call .proofIntro [quoteProof d]
  | .app a f x => call .proofApp [quoteForm a,quoteProof f,quoteProof x]
  | .dne d => call .proofDne [quoteProof d]
  | .genN d => call .proofGenN [quoteProof d]
  | .genS d => call .proofGenS [quoteProof d]
  | .specN p t d => call .proofSpecN [quoteForm p,quoteTerm t,quoteProof d]
  | .specS p i d => call .proofSpecS [quoteForm p,.nat i,quoteProof d]
  | .subst p a b e d => call .proofSubst [quoteForm p,quoteTerm a,quoteTerm b,quoteProof e,quoteProof d]
  | .ind p => call .proofInd [quoteForm p]
  | .comp p => call .proofComp [quoteForm p]

def quoteV : Value → Tree
  | .nat n => .nat n
  | .term t => quoteTerm t
  | .form p => quoteForm p
  | .law l => quoteLaw l
  | .proof d => quoteProof d
  | .pending t args => call t (args.map quoteV)

theorem construct_quote {t : Tag} {args : List Value} {v : Value}
    (h : construct t args = some v) :
    quoteV v = call t (args.map quoteV) := by
  fun_cases construct t args <;> simp_all [construct,quoteV,quoteTerm,quoteForm,quoteLaw,quoteProof] <;> subst v <;> simp [quoteV,quoteTerm,quoteForm,quoteLaw,quoteProof]

theorem const_quote (h : makeConst t = some v) :
    quoteV v = .constant t := by
  unfold makeConst at h
  split at h
  · simpa [call] using construct_quote h
  · have he : Value.pending t [] = v := Option.some.inj h
    subst v; simp [quoteV,call]

theorem call_append (t : Tag) (as : List Tree) (x : Tree) :
    call t (as ++ [x]) = .app (call t as) x := by
  simp [call,List.foldl_append]

theorem apply_quote {f x v : Value} (h : apply f x = some v) :
    quoteV v = .app (quoteV f) (quoteV x) := by
  cases f <;> simp [apply] at h
  case pending t args =>
    split at h
    · have hv := Option.some.inj h
      subst v
      simp [quoteV,List.map_append,call_append]
    · split at h
      · simpa [quoteV,List.map_append,call_append] using construct_quote h
      · contradiction


/-- Same data constructor vocabulary as the actual integrated decoder. -/
def tagName : Tag → Lean.Name
  | .termVar => ``Term.var | .termZero => ``Term.zero
  | .termSucc => ``Term.succ | .termAdd => ``Term.add | .termMul => ``Term.mul
  | .formBot => ``Form.bot | .formEq => ``Form.eq | .formMem => ``Form.mem
  | .formImp => ``Form.imp | .formAllN => ``Form.allN | .formAllS => ``Form.allS
  | .lawRefl => ``Law.refl | .lawInjective => ``Law.injective
  | .lawNonzero => ``Law.nonzero | .lawAddZero => ``Law.addZero
  | .lawAddSucc => ``Law.addSucc | .lawMulZero => ``Law.mulZero | .lawMulSucc => ``Law.mulSucc
  | .proofHole => ``Proof.hole | .proofHyp => ``Proof.hyp
  | .proofLaw => ``Proof.law | .proofIntro => ``Proof.intro | .proofApp => ``Proof.app
  | .proofDne => ``Proof.dne | .proofGenN => ``Proof.genN | .proofGenS => ``Proof.genS
  | .proofSpecN => ``Proof.specN | .proofSpecS => ``Proof.specS | .proofSubst => ``Proof.subst
  | .proofInd => ``Proof.ind | .proofComp => ``Proof.comp

theorem tagOf_tagName (t : Tag) : tagOf (tagName t) = some t := by
  cases t <;> decide

/-- Accepted names are exactly the declared primitive data constructor names;
no aliases, other constants or names with different structure. -/
theorem tagOf_sound {n : Lean.Name} {t : Tag} (h : tagOf n = some t) :
    tagName t = n := by
  simp [tagOf,List.findSome?] at h
  repeat' split at h
  all_goals simp_all [tagName]
  all_goals
    rename_i hpair
    obtain ⟨hn,ht⟩ := hpair
    cases ht
    rfl

def evalTree : Tree → Option Value
  | .constant t => makeConst t
  | .nat n => some (.nat n)
  | .app f a => do
    apply (← evalTree f) (← evalTree a)

theorem eval_quote {t : Tree} {v : Value} (h : evalTree t = some v) :
    quoteV v = t := by
  induction t generalizing v with
  | constant t => exact const_quote h
  | nat n =>
    have h' := Option.some.inj h
    subst v
    simp [quoteV]
  | app f a ihf iha =>
    cases hf : evalTree f with
    | none => simp [evalTree,hf] at h
    | some fv =>
      cases ha : evalTree a with
      | none => simp [evalTree,hf,ha] at h
      | some av =>
        simp [evalTree,hf,ha] at h
        rw [apply_quote h,ihf hf,iha ha]

def rawTree : Tree → Lean.Expr
  | .constant t => .const (tagName t) []
  | .nat n => .lit (.natVal n)
  | .app f a => .app (rawTree f) (rawTree a)

/-- Independent exact syntax projection of raw stock Expr constructor trees.
No binders, calls to definitions, or extra universe arguments. -/
def projectRaw : Lean.Expr → Option Tree
  | .const n us => if us.isEmpty then (tagOf n).map Tree.constant else none
  | .lit (.natVal n) => some (.nat n)
  | .app f x => do return .app (← projectRaw f) (← projectRaw x)
  | _ => none

theorem project_sound {e : Lean.Expr} {t : Tree} (h : projectRaw e = some t) :
    rawTree t = e := by
  induction e generalizing t with
  | const n ls =>
    cases ls with
    | cons _ _ => simp [projectRaw] at h
    | nil =>
      cases ht : tagOf n with
      | none => simp [projectRaw,ht] at h
      | some tag =>
        simp [projectRaw,ht] at h
        subst t
        simp [rawTree,tagOf_sound ht]
  | lit l =>
    cases l <;> simp [projectRaw] at h
    next n => subst t; rfl
  | app f x ihf ihx =>
    cases hf : projectRaw f with
    | none => simp [projectRaw,hf] at h
    | some tf =>
      cases hx : projectRaw x with
      | none => simp [projectRaw,hf,hx] at h
      | some tx =>
        simp [projectRaw,hf,hx] at h
        subst t
        simp [rawTree,ihf hf,ihx hx]
  | _ => simp [projectRaw] at h

theorem exact_data_model {e : Lean.Expr} {t : Tree} {v : Value}
    (h : projectRaw e = some t) (hv : evalTree t = some v) :
    rawTree (quoteV v) = e := by rw [eval_quote hv, project_sound h]

#print axioms project_sound
#print axioms exact_data_model
#print axioms tagOf_sound
#print axioms tagOf_tagName
#print axioms eval_quote
#print axioms construct_quote
#print axioms const_quote
#print axioms apply_quote
end Tests.DirectData
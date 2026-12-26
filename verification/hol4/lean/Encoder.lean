import SharedWire
namespace HOLPA.Wire
/-! Canonical tree expansion of the existing 31-tag constructor grammar. -/
inductive Tree where
  | lit (n : Nat) | tag (t : Nat) | app (f a : Tree)

def Tree.eval : Tree → Option Value
  | .lit n => some (.nat n)
  | .tag t => mkconst t
  | .app f a => apply f.eval a.eval

def Tree.nodes : Tree → Nat → List Node
  | .lit n,_ => [.litN n]
  | .tag t,_ => [.constTag t]
  | .app f a,i =>
    let fn := f.nodes i
    let an := a.nodes (i + fn.length)
    fn ++ an ++ [.applyNode (i+fn.length-1) (i+fn.length+an.length-1)]

def Tree.valid : Tree → Prop
  | .lit _ => True
  | .tag t => t ≤ 30
  | .app f a => f.valid ∧ a.valid

def Tree.values : Tree → List (Option Value)
  | .lit n => [some (.nat n)]
  | .tag t => [mkconst t]
  | .app f a => f.values ++ a.values ++ [apply f.eval a.eval]

theorem Tree.len_pos (t : Tree) (i : Nat) : 0 < (t.nodes i).length := by
  cases t <;> simp [Tree.nodes] <;> omega

theorem Tree.len_eq (t : Tree) (i : Nat) : (t.nodes i).length = t.values.length := by
  induction t generalizing i with
  | lit | tag => rfl
  | app f a hf ha => simp [Tree.nodes, Tree.values,hf,ha]

theorem Tree.last (t : Tree) : t.values.getLast? = some t.eval := by
  cases t <;> simp [Tree.values,Tree.eval]


theorem decode_append (xs ys : List Node) (vals : List (Option Value)) :
    decode (xs ++ ys) vals = (decode xs vals).bind (decode ys) := by
  induction xs generalizing vals with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,decode]
    split
    · exact ih _
    · rfl

theorem fetch_last (t : Tree) (xs : List (Option Value)) :
    fetch (xs ++ t.values) (xs.length+t.values.length-1) = t.eval := by
  have h : 0 < t.values.length := t.len_eq 0 ▸ t.len_pos 0
  unfold fetch
  rw [List.getElem?_append_right (by omega)]
  have q : xs.length+t.values.length-1-xs.length = t.values.length-1 := by omega
  rw [q, ← List.getLast?_eq_getElem?, t.last]
  rfl

theorem fetch_prefix (xs ys : List (Option Value)) (i : Nat) (h : i < xs.length) :
    fetch (xs ++ ys) i = fetch xs i := by
  simp only [fetch,List.getElem?_append_left h]

theorem Tree.decode_nodes (t : Tree) (h : t.valid) (vals : List (Option Value)) :
    decode (t.nodes vals.length) vals = some (vals ++ t.values) := by
  induction t generalizing vals with
  | lit n => rfl
  | tag t =>
    have ht : t ≤ 30 := h
    simp [Tree.nodes,Tree.values,decode,prior,row,ht]
  | app f a hf ha =>
    have hv : f.valid ∧ a.valid := h
    have lf := f.len_eq vals.length
    have la := a.len_eq (vals.length + (f.nodes vals.length).length)
    have pf := f.len_pos vals.length
    have pa := a.len_pos (vals.length + (f.nodes vals.length).length)
    simp only [Tree.nodes,Tree.values]
    rw [decode_append, decode_append, hf hv.1 vals]
    simp only [Option.bind_some]
    rw [show vals.length+(f.nodes vals.length).length = (vals++f.values).length by simp [lf]]
    rw [ha hv.2 (vals++f.values)]
    simp only [Option.bind_some]
    have ff : fetch (vals ++ f.values ++ a.values) (vals.length+(f.nodes vals.length).length-1) = f.eval := by
      rw [lf,fetch_prefix _ _ _ (by simp;omega),fetch_last]
    have fa : fetch (vals ++ f.values ++ a.values) ((vals++f.values).length+(a.nodes (vals++f.values).length).length-1) = a.eval := by
      rw [a.len_eq,fetch_last]
    have eqF : vals.length+(f.nodes vals.length).length = (vals++f.values).length := by simp [lf]
    simp only [decode,prior,row]
    rw [show (vals ++ f.values ++ a.values).length = (vals++f.values).length + a.values.length by simp [Nat.add_assoc]]
    have hf' : (vals++f.values).length-1 < (vals++f.values).length+a.values.length := by
      have : 0 < a.values.length := a.len_eq 0 ▸ a.len_pos 0
      omega
    have ha' : (vals++f.values).length+(a.nodes (vals++f.values).length).length-1 < (vals++f.values).length+a.values.length := by
      rw [a.len_eq]
      have : 0 < a.values.length := a.len_eq 0 ▸ a.len_pos 0
      omega
    rw [eqF] at ff; simp only [hf', ha', decide_true, Bool.true_and, if_true, ff, fa]; simp only [List.append_assoc]


def Tree.ctor (tag : Nat) (args : List Tree) : Tree := args.foldl Tree.app (.tag tag)
def treeTm : Tm → Tree
  | .var n => .ctor 0 [(.lit n)]
  | .zero  => .ctor 1 []
  | .succ a => .ctor 2 [(treeTm a)]
  | .add a b => .ctor 3 [(treeTm a), (treeTm b)]
  | .mul a b => .ctor 4 [(treeTm a), (treeTm b)]
def treeFm : Fm → Tree
  | .bot  => .ctor 5 []
  | .eq a b => .ctor 6 [(treeTm a), (treeTm b)]
  | .mem a i => .ctor 7 [(treeTm a), (.lit i)]
  | .imp a b => .ctor 8 [(treeFm a), (treeFm b)]
  | .allN p => .ctor 9 [(treeFm p)]
  | .allS p => .ctor 10 [(treeFm p)]
def treeAx : Ax → Tree
  | .refl a => .ctor 11 [(treeTm a)]
  | .injective a b => .ctor 12 [(treeTm a), (treeTm b)]
  | .nonzero a => .ctor 13 [(treeTm a)]
  | .addZero a => .ctor 14 [(treeTm a)]
  | .addSucc a b => .ctor 15 [(treeTm a), (treeTm b)]
  | .mulZero a => .ctor 16 [(treeTm a)]
  | .mulSucc a b => .ctor 17 [(treeTm a), (treeTm b)]
def treeCert : Cert → Tree
  | .hole  => .ctor 18 []
  | .hyp  => .ctor 19 []
  | .law l => .ctor 20 [(treeAx l)]
  | .intro d => .ctor 21 [(treeCert d)]
  | .app a f x => .ctor 22 [(treeFm a), (treeCert f), (treeCert x)]
  | .dne d => .ctor 23 [(treeCert d)]
  | .genN d => .ctor 24 [(treeCert d)]
  | .genS d => .ctor 25 [(treeCert d)]
  | .specN p t d => .ctor 26 [(treeFm p), (treeTm t), (treeCert d)]
  | .specS p i d => .ctor 27 [(treeFm p), (.lit i), (treeCert d)]
  | .subst p a b e d => .ctor 28 [(treeFm p), (treeTm a), (treeTm b), (treeCert e), (treeCert d)]
  | .ind p => .ctor 29 [(treeFm p)]
  | .comp p => .ctor 30 [(treeFm p)]
theorem treeTm_exact (x : Tm) : (treeTm x).eval = some (.term x) := by
  induction x <;> simp only [treeTm,Tree.ctor,List.foldl_cons,List.foldl_nil,Tree.eval, *] <;> rfl
theorem treeTm_valid (x : Tm) : (treeTm x).valid := by
  induction x <;> simp [treeTm,Tree.ctor,Tree.valid, *]
theorem treeFm_exact (x : Fm) : (treeFm x).eval = some (.form x) := by
  induction x <;> simp only [treeFm,Tree.ctor,List.foldl_cons,List.foldl_nil,Tree.eval, *,treeTm_exact] <;> rfl
theorem treeFm_valid (x : Fm) : (treeFm x).valid := by
  induction x <;> simp [treeFm,Tree.ctor,Tree.valid, *,treeTm_valid]
theorem treeAx_exact (x : Ax) : (treeAx x).eval = some (.law x) := by
  induction x <;> simp only [treeAx,Tree.ctor,List.foldl_cons,List.foldl_nil,Tree.eval, *,treeTm_exact] <;> rfl
theorem treeAx_valid (x : Ax) : (treeAx x).valid := by
  induction x <;> simp [treeAx,Tree.ctor,Tree.valid, *,treeTm_valid]
theorem treeCert_exact (x : Cert) : (treeCert x).eval = some (.proof x) := by
  induction x <;> simp only [treeCert,Tree.ctor,List.foldl_cons,List.foldl_nil,Tree.eval, *,treeTm_exact,treeFm_exact,treeAx_exact] <;> rfl
theorem treeCert_valid (x : Cert) : (treeCert x).valid := by
  induction x <;> simp [treeCert,Tree.ctor,Tree.valid, *,treeTm_valid,treeFm_valid,treeAx_valid]

structure Graph where
  nodes : List Node
  ti : Nat
  pi : Nat

def graph (p : Fm) (d : Cert) : Graph :=
  let ts := (treeFm p).nodes 0
  let ps := (treeCert d).nodes ts.length
  ⟨ts++ps,ts.length-1,ts.length+ps.length-1⟩

theorem graph_select (p : Fm) (d : Cert) :
    select (graph p d).nodes (graph p d).ti (graph p d).pi = some (p,d) := by
  let t := treeFm p
  let c := treeCert d
  have lt := t.len_eq 0
  have lc := c.len_eq t.values.length
  have ht := t.decode_nodes (treeFm_valid p) []
  have hc := c.decode_nodes (treeCert_valid d) t.values
  simp only [List.length_nil,List.nil_append] at ht
  change select (t.nodes 0 ++ c.nodes (t.nodes 0).length)
    ((t.nodes 0).length-1) ((t.nodes 0).length+(c.nodes (t.nodes 0).length).length-1) = _
  unfold select
  rw [decode_append, ht, Option.bind_some, lt, hc]
  have h : fetch (t.values++c.values) (t.values.length-1) = some (.form p) := by
    rw [fetch_prefix _ _ _ (by have := t.len_eq 0 ▸ t.len_pos 0; omega)]
    have ht := fetch_last t []
    simpa [t,treeFm_exact] using ht
  have h' : fetch (t.values++c.values)
      (t.values.length+(c.nodes t.values.length).length-1) = some (.proof d) := by
    rw [lc,fetch_last]
    exact treeCert_exact d
  change (do
    let .form p0 ← fetch (t.values++c.values) (t.values.length-1) | none
    let .proof d0 ← fetch (t.values++c.values) (t.values.length+(c.nodes t.values.length).length-1) | none
    pure (p0,d0)) = some (p,d)
  rw [h,h']
  rfl

theorem graph_bounds (p : Fm) (d : Cert) :
    (graph p d).ti < (graph p d).nodes.length ∧
    (graph p d).pi < (graph p d).nodes.length := by
  have ht := (treeFm p).len_pos 0
  have hc := (treeCert d).len_pos ((treeFm p).nodes 0).length
  simp only [graph,List.length_append]
  constructor <;> omega

def renderNat (n : Nat) : List Nat :=
  if n<10 then [48+n]
  else renderNat (n/10) ++ [48+n%10]
termination_by n

theorem digits_append (xs ys : List Nat) (n : Nat) :
    digits (xs++ys) n = (digits xs n).bind (digits ys) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,digits]
    split
    · rfl
    · exact ih _

theorem renderNat_digits (n : Nat) : digits (renderNat n) 0 = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [renderNat]
    split
    · simp [digits]; omega
    · rw [digits_append, ih (n/10) (by omega)]
      have m := Nat.mod_lt n (by decide : 0<10)
      have e := Nat.div_add_mod n 10
      have h₁ : ¬48+n%10<48 := by omega
      have h₂ : ¬57<48+n%10 := by omega
      have h₃ : 48+n%10-48=n%10 := by omega
      simp only [Option.bind_some,digits,decide_eq_false h₁,decide_eq_false h₂,
        Bool.false_or,Bool.false_eq_true,if_false,h₃]
      rw [e]

theorem renderNat_ne_nil (n : Nat) : renderNat n ≠ [] := by
  rw [renderNat]
  split <;> simp

theorem renderNat_head (n : Nat) (h : 0<n) : (renderNat n).head? ≠ some 48 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [renderNat]
    split
    · intro q
      have he : 48+n=48 := Option.some.inj q
      omega
    · rw [List.head?_append]; have hn := renderNat_ne_nil (n/10); cases e:renderNat (n/10) with
      | nil => contradiction
      | cons x xs =>
        simp only [List.head?_cons,Option.some_or]
        have hi := ih (n/10) (by omega) (by omega)
        rwa [e] at hi

theorem decimal_renderNat (n : Nat) : decimal (renderNat n) = some n := by
  by_cases h : n=0
  · subst n; simp [renderNat,decimal]
  · have hh := renderNat_head n (by omega)
    have hn := renderNat_ne_nil n
    have hd := renderNat_digits n
    cases e:renderNat n with
    | nil => contradiction
    | cons x xs =>
      rw [e] at hh hd
      have hx : x ≠ 48 := by simpa using hh
      cases x with
      | zero => exact hd
      | succ x =>
        -- The only non-generic decimal branches are an initial ASCII zero.
        unfold decimal
        split <;> simp_all

theorem renderNat_ascii (n : Nat) : ∀ c ∈ renderNat n, 48 ≤ c ∧ c ≤ 57 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hc
    by_cases hn : n<10
    · rw [renderNat,if_pos hn] at hc
      have he : c=48+n := List.mem_singleton.mp hc
      subst c
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · rw [renderNat,if_neg hn] at hc
      rcases List.mem_append.mp hc with h|h
      · exact ih (n/10) (by omega) c h
      · have he : c=48+n%10 := List.mem_singleton.mp h
        subst c
        have hm := Nat.mod_lt n (by decide : 0<10)
        exact ⟨Nat.le_add_right _ _, by omega⟩

theorem renderNat_no (n c : Nat) (h : c<48) : c ∉ renderNat n := by
  intro hc
  have := renderNat_ascii n c hc
  omega

theorem takeLine_roundtrip (line rest : List Nat) (h : 10 ∉ line) :
    takeLine (line ++ 10::rest) = some (line,rest) := by
  induction line with
  | nil => rfl
  | cons x xs ih =>
    have hx : x≠10 := by intro e; exact h (by simp [e])
    have hxs : 10∉xs := fun q=> h (by simp [q])
    simp [takeLine,hx,ih hxs]

theorem splitSpace_token (tok : List Nat) (h : 32∉tok) :
    splitSpace tok = [tok] := by
  induction tok with
  | nil => rfl
  | cons x xs ih =>
    have hx : x≠32 := by intro e; exact h (by simp [e])
    have hxs : 32∉xs := fun q=> h (by simp [q])
    simp [splitSpace,hx,ih hxs]

theorem splitSpace_join (tok rest : List Nat) (h : 32∉tok) :
    splitSpace (tok ++ 32::rest) = tok::splitSpace rest := by
  induction tok with
  | nil => rfl
  | cons x xs ih =>
    have hx : x≠32 := by intro e; exact h (by simp [e])
    have hxs : 32∉xs := fun q=> h (by simp [q])
    simp [splitSpace,hx,ih hxs]

def renderRow : Node → List Nat
  | .litN n => [78,32]++renderNat n
  | .constTag t => [67,32]++renderNat t
  | .applyNode f a => [65]++32::(renderNat f++32::renderNat a)

def tagOK : Node → Bool
  | .constTag t => decide (t≤30)
  | _ => true

theorem renderRow_noLF (n : Node) : 10∉renderRow n := by
  cases n <;> simp [renderRow,renderNat_no]

theorem parseRow_render (n : Node) (h : tagOK n=true) :
    parseRow (splitSpace (renderRow n)) = some n := by
  cases n with
  | litN n =>
    change parseRow (splitSpace ([78]++32::renderNat n)) = _
    rw [splitSpace_join _ _ (by decide), splitSpace_token _ (renderNat_no n 32 (by decide))]
    simp [parseRow,decimal_renderNat]
  | constTag t =>
    have ht : t≤30 := of_decide_eq_true h
    change parseRow (splitSpace ([67]++32::renderNat t)) = _
    rw [splitSpace_join _ _ (by decide), splitSpace_token _ (renderNat_no t 32 (by decide))]
    simp [parseRow,decimal_renderNat,ht]
  | applyNode f a =>
    change parseRow (splitSpace ([65]++32::(renderNat f++32::renderNat a))) = _
    rw [splitSpace_join _ _ (by decide), splitSpace_join _ _ (renderNat_no f 32 (by decide)),
       splitSpace_token _ (renderNat_no a 32 (by decide))]
    simp [parseRow,decimal_renderNat]

def renderRows : List Node → List Nat
  | [] => []
  | x::xs => renderRow x ++ 10::renderRows xs

theorem parseRows_render (ns : List Node) (rest : List Nat) (h : ns.all tagOK=true) :
    parseRows ns.length (renderRows ns++rest) = some (ns,rest) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have hn : tagOK n=true := (Bool.and_eq_true_iff.mp h).1
    have hs : ns.all tagOK=true := (Bool.and_eq_true_iff.mp h).2
    simp only [List.length_cons,renderRows,List.append_assoc,List.cons_append,parseRows]
    rw [takeLine_roundtrip _ _ (renderRow_noLF n)]
    simp only [bind,Option.bind]
    rw [parseRow_render n hn]
    simp only [bind,Option.bind]
    rw [ih hs]
    rfl

theorem Tree.nodes_tagOK (t : Tree) (h : t.valid) (i : Nat) : (t.nodes i).all tagOK=true := by
  induction t generalizing i with
  | lit => rfl
  | tag t => simpa [Tree.nodes,tagOK,Tree.valid] using h
  | app f a hf ha =>
    have hv : f.valid ∧ a.valid := h
    simp [Tree.nodes,List.all_append,hf hv.1,ha hv.2,tagOK]

theorem graph_tagOK (p : Fm) (d : Cert) : (graph p d).nodes.all tagOK=true := by
  simp [graph,List.all_append,Tree.nodes_tagOK,treeFm_valid,treeCert_valid]

def renderHeader (header : List Nat) (count : Nat) : List Nat :=
  (header++32::renderNat count)++[10]

def renderRoot (c i : Nat) : List Nat := renderHeader [c] i

theorem renderHeader_parse (header : List Nat) (n : Nat) (rest : List Nat)
    (h10 : 10∉header) (h32 : 32∉header) :
    (do let (ln,rem)←takeLine (renderHeader header n++rest)
        pure (splitSpace ln,rem) : Option (List (List Nat) × List Nat)) =
      some ([header,renderNat n],rest) := by
  have h : 10∉header++32::renderNat n := by simp [h10,renderNat_no]
  rw [show renderHeader header n++rest = (header++32::renderNat n)++10::rest by simp [renderHeader,List.append_assoc]]
  rw [takeLine_roundtrip _ _ h]
  simp only [bind,Option.bind,splitSpace_join _ _ h32,splitSpace_token _ (renderNat_no n 32 (by decide))]
  rfl

theorem parseRoot_render (c i : Nat) (rest : List Nat) (h10 : c≠10) (h32 : c≠32) :
    parseRoot c (renderRoot c i++rest) = some (i,rest) := by
  unfold parseRoot
  -- The header and one-token root use exactly the same byte framing.
  change (do let (ln,rem)←takeLine (renderHeader [c] i++rest)
             match splitSpace ln with
             | [[q],s] => if q=c then do return ((←decimal s),rem) else none
             | _=>none) = _
  have h : 10∉[c]++32::renderNat i := by simp [Ne.symm h10,renderNat_no]
  rw [show renderHeader [c] i++rest = ([c]++32::renderNat i)++10::rest by simp [renderHeader,List.append_assoc]]
  rw [takeLine_roundtrip _ _ h]
  simp [bind,Option.bind,splitSpace,h32,
    splitSpace_token _ (renderNat_no i 32 (by decide)),decimal_renderNat]

theorem takeHeader_render (head : List Nat) (n : Nat) (rest : List Nat) (h : 10∉head) :
    takeLine (renderHeader head n++rest) = some (head++32::renderNat n,rest) := by
  rw [show renderHeader head n++rest = (head++32::renderNat n)++10::rest by simp [renderHeader,List.append_assoc]]
  exact takeLine_roundtrip _ _ (by simp [h,renderNat_no])

def renderGraph (g : Graph) : List Nat :=
  renderHeader certificateHeader g.nodes.length ++
  renderRows g.nodes ++ renderRoot 84 g.ti ++ renderRoot 80 g.pi

theorem parseGraph_render (g : Graph) (hc : g.nodes.length≤2000000)
    (ht : g.ti<g.nodes.length) (hp : g.pi<g.nodes.length) (hv : g.nodes.all tagOK=true) :
    parseStream (renderGraph g) = some (g.nodes,g.ti,g.pi) := by
  unfold parseStream renderGraph
  rw [List.append_assoc,List.append_assoc,takeHeader_render _ _ _ (by decide)]
  change (match splitSpace (certificateHeader++32::renderNat g.nodes.length) with
    | [hdr,cnt] => do
      if hdr≠certificateHeader then none else
        let n←decimal cnt
        if 2000000<n then none else
          let (nodes,tail)←parseRows n (renderRows g.nodes++(renderRoot 84 g.ti++renderRoot 80 g.pi))
          let (ti,tail2)←parseRoot 84 tail
          let (pi,tail3)←parseRoot 80 tail2
          if tail3=[] ∧ ti<n ∧ pi<n then some (nodes,ti,pi) else none
    | _ => none) = _
  rw [splitSpace_join _ _ (by decide),splitSpace_token _ (renderNat_no _ 32 (by decide))]
  simp only [ne_eq,not_true_eq_false,if_false,decimal_renderNat,bind,Option.bind,Nat.not_lt.mpr hc]
  rw [parseRows_render _ _ hv]
  simp only [bind,Option.bind]
  rw [parseRoot_render _ _ _ (by decide) (by decide)]
  simp only [bind,Option.bind]
  have hr := parseRoot_render 80 g.pi [] (by decide) (by decide)
  rw [List.append_nil] at hr
  rw [hr]
  simp [ht,hp]

def certificateBytes (p : Fm) (d : Cert) : List Nat := renderGraph (graph p d)

theorem certificateBytes_parse (p : Fm) (d : Cert) (h : (graph p d).nodes.length≤2000000) :
    parseStream (certificateBytes p d) =
      some ((graph p d).nodes,(graph p d).ti,(graph p d).pi) :=
  parseGraph_render _ h (graph_bounds p d).1 (graph_bounds p d).2 (graph_tagOK p d)

theorem certificateBytes_accept (p : Peanis.Form) (d : Peanis.Proof)
    (h : (graph (Fm.ofLean p) (Cert.ofLean d)).nodes.length≤2000000) :
    verifyBytes (certificateBytes (Fm.ofLean p) (Cert.ofLean d)) = Peanis.accept .pa p d := by
  unfold verifyBytes
  rw [certificateBytes_parse _ _ h]
  change verify (graph (Fm.ofLean p) (Cert.ofLean d)).nodes (graph (Fm.ofLean p) (Cert.ofLean d)).ti (graph (Fm.ofLean p) (Cert.ofLean d)).pi = _
  unfold verify
  rw [graph_select]
  exact HOLPA.acceptance_refinement p d

def Tree.targetSafe : Tree → Prop
  | .lit _ => True
  | .tag t => t≤10
  | .app f a => f.targetSafe ∧ a.targetSafe

theorem treeTm_targetSafe (t : Tm) : (treeTm t).targetSafe := by
  induction t <;> simp [treeTm,Tree.ctor,Tree.targetSafe, *]

theorem treeFm_targetSafe (p : Fm) : (treeFm p).targetSafe := by
  induction p <;> simp [treeFm,Tree.ctor,Tree.targetSafe,treeTm_targetSafe, *]

theorem Tree.nodes_targetOK (t : Tree) (h : t.targetSafe) (i : Nat) :
    (t.nodes i).all targetNodeOK = true := by
  induction t generalizing i with
  | lit => rfl
  | tag t => simpa [Tree.nodes,targetNodeOK,Tree.targetSafe] using h
  | app f a hf ha =>
    have hv : f.targetSafe ∧ a.targetSafe := h
    simp [Tree.nodes,List.all_append,hf hv.1,ha hv.2,targetNodeOK]

def authorityNodes (p : Fm) : List Node := (treeFm p).nodes 0
def authorityRoot (p : Fm) : Nat := (authorityNodes p).length-1
def authorityBytes (p : Fm) : List Nat :=
  renderHeader authorityHeader (authorityNodes p).length ++
  renderRows (authorityNodes p) ++ renderRoot 84 (authorityRoot p)

theorem authorityPrefix_parse (p : Fm) (rest : List Nat)
    (hc : (authorityNodes p).length≤2000000) :
    parseTargetPrefix (authorityBytes p++rest) =
      some (authorityNodes p,authorityRoot p,rest) := by
  have hb : authorityRoot p < (authorityNodes p).length := by
    have := (treeFm p).len_pos 0
    simp only [authorityRoot,authorityNodes]
    omega
  unfold parseTargetPrefix authorityBytes
  rw [List.append_assoc,List.append_assoc,takeHeader_render _ _ _ (by decide)]
  change (match splitSpace (authorityHeader++32::renderNat (authorityNodes p).length) with
    | [hdr,cnt] => do
      if hdr≠authorityHeader then none else
        let n←decimal cnt
        if 2000000<n then none else
          let (nodes,tail)←parseRows n (renderRows (authorityNodes p)++(renderRoot 84 (authorityRoot p)++rest))
          if !(nodes.all targetNodeOK) then none else
            let (ti,rem)←parseRoot 84 tail
            if ti<n then some (nodes,ti,rem) else none
    | _ => none) = _
  rw [splitSpace_join _ _ (by decide),splitSpace_token _ (renderNat_no _ 32 (by decide))]
  simp only [ne_eq,not_true_eq_false,if_false,decimal_renderNat,bind,Option.bind,Nat.not_lt.mpr hc]
  have hv : (authorityNodes p).all tagOK=true := Tree.nodes_tagOK _ (treeFm_valid p) _
  rw [parseRows_render _ _ hv]
  have ho := Tree.nodes_targetOK _ (treeFm_targetSafe p) 0
  simp only [authorityNodes] at *
  simp only [ho,Bool.not_true]
  rw [parseRoot_render _ _ _ (by decide) (by decide)]
  have hlt : ((treeFm p).nodes 0).length-1 < ((treeFm p).nodes 0).length := hb
  simp [authorityRoot,authorityNodes,hlt]

theorem authorityRoot_exact (p : Fm) (h : (fscoped p 0 0 && first p) = true) :
    targetRoot (authorityNodes p) (authorityRoot p) = some p := by
  let t := treeFm p
  have hd := t.decode_nodes (treeFm_valid p) []
  simp only [List.length_nil,List.nil_append] at hd
  have hf := fetch_last t []
  simp only [List.length_nil,Nat.zero_add,List.nil_append] at hf
  unfold targetRoot authorityNodes authorityRoot
  change (do let vals←decode (t.nodes 0) []
             let .form q ← fetch vals ((t.nodes 0).length-1) | none
             if fscoped q 0 0 && first q then some q else none) = _
  rw [hd,t.len_eq]
  change (do let .form q ← fetch t.values (t.values.length-1) | none
             if fscoped q 0 0 && first q then some q else none) = _
  rw [hf,treeFm_exact]
  simp [bind,Option.bind,h]

theorem authorityBytes_exact (p : Fm)
    (hc : (authorityNodes p).length≤2000000) (h : (fscoped p 0 0 && first p) = true) :
    parseTargetStream (authorityBytes p) = some p := by
  unfold parseTargetStream
  have hp := authorityPrefix_parse p [] hc
  rw [List.append_nil] at hp
  rw [hp]
  exact authorityRoot_exact p h

theorem certificateBytes_against (p expected : Peanis.Form) (d : Peanis.Proof)
    (hc : (graph (Fm.ofLean p) (Cert.ofLean d)).nodes.length≤2000000) :
    stockVerifyAgainst (Fm.ofLean expected) (certificateBytes (Fm.ofLean p) (Cert.ofLean d)) =
      (decide (p=expected) && Peanis.accept .pa p d) := by
  unfold stockVerifyAgainst
  rw [certificateBytes_parse _ _ hc]
  change (match select (graph (Fm.ofLean p) (Cert.ofLean d)).nodes
        (graph (Fm.ofLean p) (Cert.ofLean d)).ti (graph (Fm.ofLean p) (Cert.ofLean d)).pi with
      | none=>false
      | some (q,e)=>decide (q.toLean=(Fm.ofLean expected).toLean) && Peanis.accept .pa q.toLean e.toLean) = _
  rw [graph_select]
  simp [Fm.roundtripLean,Cert.roundtripLean]

theorem combinedBytes_exact (p expected : Peanis.Form) (d : Peanis.Proof)
    (ha : (authorityNodes (Fm.ofLean expected)).length≤2000000)
    (hc : (graph (Fm.ofLean p) (Cert.ofLean d)).nodes.length≤2000000)
    (h : (fscoped (Fm.ofLean expected) 0 0 && first (Fm.ofLean expected)) = true) :
    verifyGeneric (authorityBytes (Fm.ofLean expected) ++ certificateBytes (Fm.ofLean p) (Cert.ofLean d)) =
      (decide (p=expected) && Peanis.accept .pa p d) := by
  unfold verifyGeneric
  rw [authorityPrefix_parse _ _ ha]
  change (match targetRoot (authorityNodes (Fm.ofLean expected)) (authorityRoot (Fm.ofLean expected)) with
    | none=>false
    | some q=>verifyAgainst q (certificateBytes (Fm.ofLean p) (Cert.ofLean d))) = _
  rw [authorityRoot_exact _ h]
  exact (against_acceptance_exact _ _).trans (certificateBytes_against p expected d hc)

/-- Fail closed outside the supported target/expanded-row domain. The caller
    supplies a separately authenticated expected target; it is not chosen by
    the candidate certificate. This deliberately does not trust JSON parsing,
    library expansion, or a host file adapter as part of the proof. -/
def encode (expected goal : Peanis.Form) (proof : Peanis.Proof) :
    Option (List Nat × List Nat) :=
  let e := Fm.ofLean expected
  let p := Fm.ofLean goal
  let d := Cert.ofLean proof
  if (authorityNodes e).length≤2000000 ∧ (graph p d).nodes.length≤2000000 ∧
      (fscoped e 0 0 && first e)=true then
    some (authorityBytes e, certificateBytes p d)
  else none

theorem encode_exact (expected goal : Peanis.Form) (proof : Peanis.Proof) (a b : List Nat)
    (h : encode expected goal proof = some (a,b)) :
    parseTargetStream a = some (Fm.ofLean expected) ∧
    verifyGeneric (a++b) = (decide (goal=expected) && Peanis.accept .pa goal proof) := by
  unfold encode at h
  dsimp only at h
  split at h
  · rename_i hcap
    have he : authorityBytes (Fm.ofLean expected)=a ∧
        certificateBytes (Fm.ofLean goal) (Cert.ofLean proof)=b := Prod.mk.inj (Option.some.inj h)
    rcases he with ⟨ha,hb⟩
    subst a; subst b
    exact ⟨authorityBytes_exact _ hcap.1 hcap.2.2,
      combinedBytes_exact goal expected proof hcap.1 hcap.2.1 hcap.2.2⟩
  · contradiction

#print axioms encode_exact
#print axioms Nat.strongRecOn
#print axioms renderNat.eq_1
#print axioms Nat.div_add_mod
#print axioms Nat.mod_lt
#print axioms Tree.decode_nodes
#print axioms renderNat
#print axioms renderNat_digits
#print axioms renderNat_head
#print axioms renderNat_ne_nil
#print axioms renderNat_ascii
#print axioms decimal_renderNat
#print axioms renderNat_no
#print axioms parseRow_render
#print axioms parseRows_render
#print axioms renderHeader_parse
#print axioms parseRoot_render
#print axioms takeHeader_render
#print axioms parseGraph_render
#print axioms graph_bounds
#print axioms graph_tagOK
#print axioms treeFm_valid
#print axioms treeCert_valid
#print axioms Tree.nodes_tagOK
#print axioms graph_select
#print axioms certificateBytes_parse
#print axioms certificateBytes_accept
#print axioms authorityPrefix_parse
#print axioms authorityBytes_exact
#print axioms certificateBytes_against
#print axioms combinedBytes_exact
end HOLPA.Wire

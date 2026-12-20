import Peanis.Self.Execute
import Peanis.Protocol

/- Exercise raw certificates before front-end diagnostics can replace a
   failing node by a hole. These are regression tests for untrusted search.
   The universal theorems are checked separately by Audit.lean. -/
namespace Peanis.Self.Tests

private def eq0 := Form.eq .zero .zero
private def refl0 := Proof.law (.refl .zero)
private def member := Form.mem (.var 0) 0

private def corpus : List (Theory × Form × Proof) :=
  let a := Term.add .zero (.succ .zero)
  let b := Term.mul a a
  let laws : List Law := [.refl a,.injective a b,.nonzero b,.addZero b,
    .addSucc b a,.mulZero a,.mulSucc a b]
  let subN := Form.allS (.imp member member)
  let proofN := Proof.genN (.genS (.intro .hyp))
  let inner := Form.mem (.var 0) 1
  let subS := Form.allS (.allN (.imp inner inner))
  let proofS := Proof.genS (.genS (.genN (.intro .hyp)))
  let deep := Form.allN (.imp (.eq (.var 1) (.var 0))
    (.mem (.add (.var 1) (.mul (.var 0) (.var 1))) 0))
  let mixed := Form.imp (.allS member) (.allS member)
  let outside := Form.imp inner inner
  let motive := Form.eq (.var 1) (.var 0)
  let scope := Form.imp eq0 (.allS (.imp .bot eq0))
  let ax := Form.allS eq0
  (laws.map (fun law => (.pa,law.claim,.law law))) ++ [
    (.pa,.imp eq0 eq0,.intro .hyp),
    (.pa,.imp eq0 (.imp .bot eq0),.intro (.intro .hyp)),
    (.pa,eq0,.app eq0 (.intro .hyp) refl0),
    (.pa,eq0,.dne (.intro (.app eq0 .hyp refl0))),
    (.pa,.allN eq0,.genN refl0),
    (.aca0,scope,.intro (.genS (.intro .hyp))),
    (.pa,.allN motive.inductionAx,.genN (.ind motive)),
    (.aca0,.allN (.allS (outside.atS 0)),.genN (.genS (.specS outside 0 (.genS (.intro .hyp))))),
    (.aca0,subN.atN a,.specN subN a proofN),
    (.aca0,.allS (subS.atS 0),.genS (.specS subS 0 proofS)),
    (.aca0,.allS deep.inductionAx,.genS (.ind deep)),
    (.aca0,.allS deep.comprehension,.genS (.comp deep)),
    (.aca0,mixed.atN .zero,.subst mixed .zero .zero refl0 (.intro .hyp)),
    (.pa,eq0,.hole), (.pa,eq0,.hyp), (.pa,.bot,.intro .hyp),
    (.pa,.eq (.var 0) (.var 0),.law (.refl (.var 0))),
    (.aca0,.mem .zero 0,.hyp), (.pa,eq0,.law (.refl a)),
    (.pa,eq0,.app ax (.intro refl0) (.genS refl0)),
    (.pa,ax,.genS refl0), (.aca0,eq0,.genS refl0),
    (.pa,eq0,.genN refl0), (.aca0,eq0,.specS subS 0 proofS),
    (.aca0,ax.inductionAx,.ind ax), (.aca0,ax.comprehension,.comp ax),
    (.pa,eq0,.subst eq0 a b refl0 refl0), (.aca0,eq0,.specN subN a proofN),
    (.aca0,.imp (.mem .zero 0) (.mem .zero 0),.intro .hyp),
    (.pa,.allN (.imp (.eq (.var 0) .zero) (.allN (.eq (.var 0) .zero))),
      .genN (.intro (.genN .hyp)))]

private def run : IO Unit := do
  let mut inputs := corpus
  for src in [include_str "../Examples/zero_add.json",include_str "../Examples/multiples.json",
      include_str "../Examples/conservation.json",include_str "../Examples/library.json",
      include_str "../Examples/divides_self.json"] do
    let r ← IO.ofExcept (Protocol.parse src)
    inputs := (r.mode,r.goal,r.cert) :: inputs
  -- A hole is a valid syntax tree. No successful check can visit this
  -- guard, so test the leaf receipt for its sort directly.
  let a := Symbolic.r_isD Symbolic.p_hole
  let some rule := (Execute.rules[a.symbol]?.getD #[]).find? (·.name == "wf_hole")
    | throw (IO.userError "missing syntax guard for holes")
  unless (Receipt.start rule.address).verifies program seed a.symbol (codeD .hole) do
    throw (IO.userError "hole rejected as syntax")
  let mut hits : List String := [rule.name]
  let mut total := 0
  let mut accepted := 0
  for (m,p,d) in inputs do
    let other := if m == .pa then Theory.aca0 else .pa
    for (u,q,w) in [(m,p,d),(other,p,d),(m,eq0,d),(m,p,Proof.hole),(m,p,Proof.hyp),
        (m,Form.imp p .bot,d),(m,Form.bot,d),(m,p,Proof.intro d)] do
      let result ← IO.ofExcept (Execute.execute u q w)
      total := total+1
      unless result.accepted == accept u q w do
        throw (IO.userError s!"interpreter disagreement {repr (u,q,w)}")
      for entry in result.run.entries do
        if !hits.contains entry.name then hits := entry.name :: hits
      if result.accepted then
        accepted := accepted+1
        let some receipt := result.receipt | throw (IO.userError "missing receipt")
        unless verify u q w receipt do throw (IO.userError "invalid receipt")
        for bad in [Receipt.start .here,Receipt.bind receipt (.num 0),Receipt.use receipt receipt] do
          if verify u q w bad then throw (IO.userError "bad receipt accepted")
        if verify u q .hole receipt || verify u .bot w receipt then
          throw (IO.userError "receipt not bound to original target and proof")
      else if result.receipt.isSome then throw (IO.userError "receipt for rejected proof")
  let missed := Symbolic.names.filter (fun name => !hits.contains name)
  if !missed.isEmpty then throw (IO.userError s!"unvisited rules {missed}")
  IO.println s!"PeanisPeanis {total} raw trials, {accepted} receipts, {hits.length} rules covered"
  if accepted < 20 || accepted+20 ≥ total then throw (IO.userError "insufficient test diversity")

#eval run
end Peanis.Self.Tests

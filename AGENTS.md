# Peanis v0.0.4 proof agent

Work from the checkout root. Build with `lake build` and the default pinned stock Lean 4.33.1. Official Lean 4.37.1 is also supported; use a separate checkout and the exact compiler environment/test workflow in [supported toolchains](docs/toolchains.md). No external Lean packages are required by the main package. If Elan in Windows PowerShell cannot find its home, set it for this session.

```powershell
$env:ELAN_HOME = Split-Path -Parent (Split-Path -Parent (Get-Command elan.exe).Source)
```

Below, `peanis` means `.lake/build/bin/peanis` or `.\.lake\build\bin\peanis.exe`. Use the executable directly for JSON consumers. Lake may add logs. Read [the machine grammar](docs/interface.json) with `peanis reference` and [the shape schema](docs/request.schema.json) with `peanis schema`. Use `peanis help` for flags.

## Immutable tasks

1. Preserve the original JSON task `[theory,goal,proof]`. Copy it, then edit **only index 2**. Never solve a task by changing the checker, the requested theory, the goal or the audit.
2. Start `peanis serve` once. Send one compact JSON line per candidate. Flush and read one response line. Trials share no hypotheses. Use `peanis check FILE TASK` to check the pin during search.
3. On `ok:false`, repair `issues[*].path` from the request root. The arrays use zero-based indices. Each issue gives `reason`, normalized `goal`, newest-first `context` and an optional actual `claim`. Malformed syntax can return `error` instead. Put `"?"` at a subtree to reveal its obligations. Multiple sibling issues can be repaired in one pass.
4. On `ok:true`, run `peanis verify FILE TASK`. Require exit 0, `ok:true`, `kernel:true` and zero axioms for both exported declarations. This pins the expanded formula and the theory. Preserve the task, submission and output. To save standalone Lean use `peanis emit FILE TASK` and run `lean Replay.lean` on the UTF-8 source. The opt-in `verify-fast FILE TASK` uses the stock-only hybrid checker; require the returned actual receipt schema and `emitCommand`, then independently replay its matching source. The new certificate-specific schema requires six zero-axiom audit lines and exact certificate acceptance. Do not relabel it as a legacy receipt.
5. Report the input theory and the verified output theory. An ACA₀ certificate stays an ACA₀ result until you obtain and verify a PA certificate. There is no implicit mode switch.

Direct DAG checks are available for an explicitly pinned closed PA task with
placeholder proof `"?"`. `encode-dag REPLAY OUT` is an untrusted encoder;
`check-dag PC4 TASK [LIMITS]` and `check-dag-packed PACK TASK PC4_SHA256 [LIMITS]`
operate on shared primitive rows and report `engine:"direct-dag-runtime"` and
`kernel:false`; never substitute these runtime reports for the independent
stock replay evidence required by step 4. Preserve the exact task, packet
SHA-256, and actual resource limits; a rejection may be a resource limit.
See [direct DAG documentation](docs/direct-dag.md).

CLI exits are 0 for success, 1 for rejection and 2 for usage or I/O errors. A `serve` process exits 0 on EOF even if some trials failed. A timeout or search failure says nothing about provability. Use Node for deeply nested JSON and UTF-8 without BOM for files. See [PowerShell output](README.md#get-a-pa-certificate-from-an-aca₀-proof).

## Proof instructions

`["pa" | "aca0", F, D]` denotes a request with one of the two literal theory strings. Use arrays of exact arity. Bare words in the following grammar stand for JSON strings. Operators in brackets are strings too. The outer goal must be closed. The annotation on a subproof can contain fresh parameters.

```text
a,b,t = 0..255 | [v,i] | [s,a] | [+,a,b] | [*,a,b] | [pair,a,b]
F,A,B,P = bot | [=,a,b] | [in,t,i] | [imp,A,B] | [all,P] | [allS,P]
          | [not,A] | [and,A,B] | [iff,A,B] | [ex,P] | [exS,P]
          | [ind,P] | [comp,P] | [le,a,b] | [lt,a,b] | [within,a,b,r]
          | [qeq,U,V] | [qle,U,V] | [qnear,U,V,r,k] | [ceq,X,Y] | [cnear,X,Y,r,k]
          | [peanispeanis,a,b,t] | mertens
U,V = [a,b,d] | [qneg,U] | [q+,U,V] | [q*,U,V] | [qscale,U,n,d]
X,Y = [a,b,c,e,d] | [c+,X,Y] | [c*,X,Y] | [cscale,X,n,d]
D,E = ? | hyp | rfl | [intro,D] | [gen,D] | [genS,D] | [mp,A,D,E]
      | [have,A,D,E] | [dne,D] | [absurd,D] | [both,D,E] | [left,B,D] | [right,A,D]
      | [spec,P,t,D] | [specS,P,i,D] | [witness,t,D] | [witnessS,i,D]
      | [obtain,P,D,E] | [obtainS,P,D,E] | [subst,P,a,b,D,E] | [trans,t,D,E]
      | [congrS,D] | [congr,t,a,b,D] | [symm,D] | [rw,a,b,D,E]
      | [induct,D,E] | [ind,P] | [comp,P] | [inj,a,b] | [nz,a]
      | [add0,a] | [addS,a,b] | [mul0,a] | [mulS,a,b]
      | [use,name,...terms] | simp | ring | induction | auto | [receipt,trace]
outer proof = D | [library,[[name,F,D],...],D]
```

- Number and set indices are independent. Slot 0 is the nearest binder of that sort. In `["all",["allS",["in",["v",0],0]]]` both indices are zero. `gen` and `genS` shift the corresponding context. PA excludes set variables and set quantifiers. ACA₀ permits set parameters in induction and comprehension predicates and excludes set quantification in them.
- `intro` adds an antecedent. `mp` proves A → goal and A. `have` adds A after proving it. `both` pairs two subproofs. For `left`, supply the missing right conjunct B. For `right`, supply the left conjunct A. `absurd` asks for falsity. `dne` asks for the double negation of the goal.
- `spec` proves P[t] from ∀n P. `specS` uses an existing set index. `witness` and `witnessS` instantiate an existential. `obtain` proves ∃n P then works under a fresh number with P assumed and the goal shifted. `obtainS` is its set analogue.
- `subst` uses a=b and P[a] to prove P[b]. The motive binds slot 0, shifting outer number variables up one. `congr` uses the analogous term template. `rw` proves a=b, then solves the goal with every a replaced by b under binders. `trans` supplies a middle term. `symm` reverses the goal.
- `induct` asks for the base and a successor step with the induction hypothesis. `ind` and `comp` match exact schema instances. The seven arithmetic laws (including `rfl`) use syntactic equality. See [all rule signatures](docs/language.html).
- Rational [a,b,d] encodes (a−b)/(d+1). Complex [a,b,c,e,d] has imaginary numerator c−e. Scaling multiplies by n/(d+1). `within` bounds |a−b| by r. `qnear` and `cnear` bound the absolute error in each coordinate by r/(k+1). `r`, `k`, `n` and all components are number terms.
- For a concrete estimate keep `qnear` or `cnear` as the outermost formula. The Lean export then also proves `Replay.errorBound` without a classical premise. Use the [rational comparison](Examples/rational_error.json) for an example. Expand to primitive syntax separately if needed. For uniform estimates see [complex squaring](Examples/complex_square_modulus.json).

## Search and reuse

Try `"hyp"`, `"rfl"`, `"simp"`, `"ring"`, `"induction"` or `"auto"` in the proof field. They expand to primitive certificates. Each automation pass has a finite work budget. For an induction failure, switch to `["induct","?","?"]`. Use `peanis library-index`, then `peanis library add_comm` and `peanis specialize add_comm '[1]'`. The resulting proof subtree is `["use","add_comm",1]`. Check `closed` before using a specialization as a whole task.

A local library contains only closed PA formulas. Declarations can use builtins and earlier rows. Use each name once, with no forward reference or shadowing. Even unused rows must check. `peanis expand FILE TASK` returns the primitive submission. A separate replay against TASK prevents substitution of a different goal.

The two holes in [Examples/holes.json](Examples/holes.json) are at [2,1] and [2,2]. The complete manual proof is

```json
["pa",["all",["=",["+",0,["v",0]],["v",0]]],["induct",["add0",0],["trans",["s",["+",0,["v",0]]],["addS",0,["v",0]],["congrS","hyp"]]]]
```

## Theory conversion and self-verification

- Given an accepted ACA₀ proof with a first-order conclusion, run `peanis conserve SOURCE PA_TASK`. PA_TASK must pin that same formula with theory `pa`. Save the returned JSON and run `peanis verify OUTPUT PA_TASK`. The general elimination theorem is [Conservation.complete](Peanis/Conservation.lean). Set-valued conclusions are outside its domain.
- `peanis self FILE TASK` runs the object program. `self-verify` additionally checks the receipt and the ordinary certificate in Lean. `self-emit` saves both. `reflect` produces a **new ACA₀ task** about a small finite input. Its proof is separate from the original task. `checker form` returns the open predicate whose number slots 0, 1 and 2 are proof, formula and theory codes.
- `Replay.exportedNegative` is unconditional. Read the type of `Replay.exported`. It can require an explicit excluded-middle argument even with zero axioms. Do not claim witness extraction, unconditional classical recovery, or internal consistency. The `mertens` example is an open proposal. Its equivalence to RH has no Peanis proof here.

## MCP and maintenance

Start `node mcp/server.mjs` over stdio. Use `peanis_trials` with `{task,proofs}` for batches and `peanis_verify` or `peanis_self_verify` with `{task,submission}` to close a task. Use nonnegative safe integers written as decimal digits. Read [the MCP reference](docs/mcp.html) for the other tools. Inspect the returned `ok` independently of the transport's `isError`.

Run `node scripts/test.mjs` for release checks. Keep all generated files synchronized using `node scripts/arithmetic.mjs`, `node scripts/analysis.mjs`, `node scripts/pp-generate.mjs`, `node scripts/interface.mjs` and `node scripts/pages.mjs`. Changes to rules must still satisfy the general correctness, conservation and agreement proofs. Keep proof search outside the trusted checker. Keep publishing under owner control.

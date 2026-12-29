<img src="docs/peanis.svg" alt="Peanis" width="78">

# Peanis v0.0.4

Peanis is a proof language for agents working in **first-order Peano arithmetic (PA)** and **two-sorted arithmetic with arithmetical comprehension (ACA₀)**. Give it a fixed task and a JSON proof tree. It returns local diagnostics or a finite certificate you can replay in stock Lean.

[Agent guide](AGENTS.md) · [Language and CLI](https://levkropp.github.io/peanis/language.html) · [Lemma catalog](https://levkropp.github.io/peanis/library.html) · [MCP](https://levkropp.github.io/peanis/mcp.html) · [Local docs](docs/index.html)

For reusable PA lemmas and an evidence-aware Mathlib-to-PA port, see the companion [Peanlib](https://github.com/levkropp/peanlib) repository. Its checked certificates replay independently in stock Lean.

For an optional independent PA formalization, see [HOL4 / CakeML verification](verification/hol4/README.md): shared primitive checker rules, universal stock-Lean acceptance equivalence, HOL4 PA soundness, and actual CakeML source semantics. This is separate from the stock verification path and does not claim correctness of a native executable.

For the machine-checked first-order consistency bridge, see [Con(PA) and Gödel's second incompleteness theorem](formalization/conpa/README.md). Stock Lean proves that the literal Peanis PA checker consistency sentence is not derivable in Peanis PA. This external metatheorem uses Lean's standard axioms in a separately pinned Lean 4.37.1 / Foundation companion; it adds no axiom or dependency to the main Peanis language or checker.

## First replay

Install the default [lean-toolchain](lean-toolchain), Lean 4.33.1 with Lake. Official Lean 4.37.1 is also supported; see [both pinned toolchains and separate-checkout verification](docs/toolchains.md). There are no Mathlib or other package dependencies in the main package. From the checkout root run

```sh
lake build
lake exe peanis verify Examples/zero_add.json Examples/holes.json
lake exe peanis self-verify Examples/zero_add.json Examples/holes.json
```

The two files have the same PA goal, ∀n, 0+n=n. Only the first supplies the complete proof. Require exit status 0, `ok:true` and `kernel:true`. The second verification also checks a PeanisPeanis computation. Try `lake exe peanis check Examples/holes.json` to see the two missing branches and their exact replacement paths. This last command intentionally exits 1.

A complete Peanis submission for the same task fits on one line.

```json
["pa",["all",["=",["+",0,["v",0]],["v",0]]],"induction"]
```

Run the built executable directly for machine output. It lives at `.lake/build/bin/peanis` or `.lake\build\bin\peanis.exe` on Windows. `peanis help` lists commands, `peanis reference` describes the syntax and `peanis schema` prints [JSON Schema](docs/request.schema.json). The `serve` command accepts one request per line. Node 22 or newer is also required for the optional compressed and direct DAG transport commands, in addition to MCP, regeneration, and integration tests.

## Fast stock PA verification (opt-in)

Use `verify-fast FILE TASK` for the hybrid official-stock checker. Larger
primitive PA certificates use a certificate-specific proof of the exact
original acceptance theorem, checked by stock Lean with all six original
receipt theorem types. Small or unsupported inputs use the legacy verifier.
Use the response’s `emitCommand` for the matching standalone source and
independently replay it in stock Lean. The new explicit receipt schema is
not a legacy receipt. Normal `verify` and `emit` retain their historical
behavior. `verify-checked` forces the exact certificate-specific path on
supported PA inputs. The older direct-derivation-only option remains an
experimental separate schema. See [the trust boundary](docs/direct-pa.md).
v0.0.3 introduced optional [combined task-pinned verification and emission](docs/combined-cli.md). It preserves independent stock standalone replay.
## Direct compressed PA certificates (v0.0.4)

The direct checker operates on shared primitive-proof DAG rows rather than
reconstructing a repeated `Proof` tree. In stock Lean,
`Peanis.Compressed.RelativeWire.acceptRelativeBytes_correct` proves that
acceptance by the pure direct byte checker implies `Derives .pa [] target`,
with zero axiom dependencies. The target remains an independently supplied
explicit closed PA task. Existing stock verification and receipt commands
remain available and unchanged.

```sh
node -e 'const fs=require("fs"); const t=JSON.parse(fs.readFileSync("Examples/holes.json")); t[2]="?"; fs.writeFileSync("task.json",JSON.stringify(t))'
lake exe peanis emit-checked Examples/zero_add.json task.json > Replay.lean
lake exe peanis encode-dag Replay.lean proof.pc4
lake exe peanis check-dag proof.pc4 task.json
lake exe peanis dag-compress proof.pc4 proof.pnc brotli
# Substitute the packetSHA256 printed by encode-dag or dag-compress.
lake exe peanis check-dag-packed proof.pnc task.json PC4_SHA256
```

Use a task with the final proof field `"?"`. The encoder is untrusted and
its output is checked against the external task; transport SHA-256 checks
are not used as mathematical proof. The direct runtime reports `kernel:false`
to distinguish it from independent standalone stock replay. The pure checker
soundness theorem is not a native executable or Brotli codec verification.

On seven actual V3 Peanlib proofs, the measured direct+Brotli transport
(including all seven headers) was **555,468 bytes versus 12,251,410 bytes**
of the original high-level proof JSON, a **95.47% aggregate reduction**.
All seven direct packets were accepted against their original independent
PA tasks, three with default limits and four using larger explicit syntax
budgets. This is a measured sample, not a universal ratio, a speedup claim,
or a proof of a resource bound. See [direct DAG format, limits and trust
boundary](docs/direct-dag.md) for details and actual workflow.

## What you can prove and export

| Capability | Try it | Guarantee |
| --- | --- | --- |
| 112 composable PA lemmas | `peanis library series` | Checked proofs, with each transitive dependency included once. |
| Arithmetic and induction | [Polynomial](Examples/polynomial.json) · [Rewrite](Examples/rewrite.json) · [Induction](Examples/induction.json) | Bounded search generates primitive proof steps. Failure is inconclusive. |
| ACA₀ elimination | [Set-based proof](Examples/conservation.json) | Every accepted ACA₀ proof of a closed first-order formula yields a PA proof of exactly that formula. |
| Rational and complex estimates | [Triangle inequality](Examples/rational_triangle.json) · [Series limit](Examples/complex_series_limit.json) | Signed arithmetic, positive denominators and explicit errors expand into arithmetic formulas. |
| PeanisPeanis | [Object proof](Examples/peanispeanis.json) | The checker expressed inside Peanis agrees with the reference checker for every finite input. |
| Standalone Lean | `peanis emit Examples/multiples.json` | A single file includes the checker, certificate, soundness argument, statement and axiom audit. |

Use `peanis library-index` for compact discovery and `peanis specialize add_comm '[2,3]'` for a concrete proof subtree. `peanis expand FILE TASK` removes proof macros and library references. The [library](Peanis/Library.lean), [automation](Peanis/Automation.lean) and [protocol](Peanis/Protocol.lean) cannot add a rule to the [kernel](Peanis/Kernel.lean).

### Get a PA certificate from an ACA₀ proof

The [example](Examples/conservation.json) forms a set by comprehension, then inducts on membership. Its input certificate uses set rules. Its conclusion is arithmetic. In a POSIX shell run

```sh
P=.lake/build/bin/peanis
"$P" conserve Examples/conservation.json Examples/holes.json > PA.json
"$P" verify PA.json Examples/holes.json
"$P" emit PA.json Examples/holes.json > Replay.lean
lean Replay.lean
```

Windows PowerShell 5 writes redirected text as UTF-16 by default. Use UTF-8 without a byte order mark.

```powershell
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$P = '.\.lake\build\bin\peanis.exe'
$json = & $P conserve Examples/conservation.json Examples/holes.json
if ($LASTEXITCODE) { throw 'Conversion failed' }
[IO.File]::WriteAllText("$PWD\PA.json", $json, [Text.UTF8Encoding]::new($false))
& $P verify PA.json Examples/holes.json
if ($LASTEXITCODE) { throw 'Verification failed' }
$source = & $P emit PA.json Examples/holes.json
if ($LASTEXITCODE) { throw 'Export failed' }
[IO.File]::WriteAllLines("$PWD\Replay.lean", [string[]]$source, [Text.UTF8Encoding]::new($false))
lean Replay.lean
```

[Conservation.complete](Peanis/Conservation.lean) quantifies over **all** accepted ACA₀ certificates whose conclusion satisfies `Form.firstOrder`. A proof-dependent evaluator interprets set parameters by first-order predicates and reifies the arithmetic conclusion as a PA proof. `Conservation.correct` gives the converse domain and output checks for each successful return. Elimination is explicit and uses no search. Neither the theory nor the formula in a pinned PA task can change. Finite resources still limit practical proof sizes.

### Work with estimates

A rational `[p,m,d]` denotes (p−m)/(d+1). A complex input `[p,m,i,j,d]` has real and imaginary numerators p−m and i−j with the same positive denominator. `cnear` bounds the absolute error of **each coordinate** by r/(k+1). All notation expands by clearing positive denominators.

The [Lean semantics](Peanis/Analysis/Semantics.lean) prove these comparisons for every input expression, with positive denominators and signed `Int` numerators. When the outer goal is `qnear` or `cnear`, both export commands include an unconditional `Replay.errorBound` for the corresponding integer inequality. Try the [one-sixth estimate](Examples/rational_error.json).

For z in this representation the library treats the series with terms z/((n+1)(n+2)), starting at n=0. Its first n terms sum to z·n/(n+1). Write R = p+m+i+j. The PA proofs give both a limit bound and a Cauchy bound at precision 1/(k+1) once the indices are at least R·(k+1). [A concrete instance](Examples/complex_cutoff.json) uses z = ½−i and cutoff 14. Separate ACA₀ proofs establish [existence](Examples/series_existence.json) and [uniqueness](Examples/series_uniqueness.json) for the scaled numerator graph. The [analysis guide](docs/analysis.html) states the conventions and the exact scope of the results.

The [uniform linearization theorem](Examples/complex_square_modulus.json) bounds the error of approximating (z+h)² by z(z+2h) over rational complex pairs. If the coordinates of h have absolute value at most ρ and 2ρ(k+1) ≤ 1, each error is at most ρ/(k+1). The cutoff works at every base point z.

### Check the checker

[PeanisPeanis](Peanis/Self/Checker.json) is a finite program with 83 computational clauses and 44 sort checks. It expands to an [ACA₀ predicate](Peanis/Self/Program.lean) on arithmetic codes for a theory, formula and proof. The interpreter keeps large codes as trees. The two input modes remain distinct.

- [Self.agreement](Peanis/Self.lean) proves semantic agreement for arbitrary finite inputs, including rejected ones. `Self.accept_runs` proves agreement for finite executions. `Self.no_junk` excludes successful computations on malformed codes.
- [Self.verify_iff](Peanis/Self/Receipt.lean) proves that a valid receipt exists exactly for accepted inputs. `self-emit` includes an independently checkable derivation and the general agreement proofs.
- [Self.internal](Peanis/Self/Internal.lean) proves externally that an ordinary ACA₀ certificate of the individual checker statement exists exactly when the input is accepted. `reflect` materializes small instances. The size bound on explicit arithmetic expansion leaves the general theorem unrestricted.

The parser, tactic search and MCP adapter run outside this object program. No internal consistency axiom or reflection rule is added.

## Foundations and trust

`lake build` checks the [correctness proofs](Peanis/Correctness.lean) and [audit](Audit.lean). The audit checks the named roots, the checker rule projections and every theorem in the imported Peanis and Examples namespaces. They have **no axiom dependencies**, including no `Classical.choice`, `propext` or `Quot.sound`. The object calculus is classical. The [model](Peanis/Model.lean) interprets membership by double negation. The consistency result is external and relative to Lean’s metatheory.

[Translation](Peanis/Translation.lean) proves syntactic round-trip and semantic preservation for all formulas. `negative_iff` and `export_negative` justify the unconditional `Replay.exportedNegative`. The ordinary reading, `Replay.exported`, exposes an excluded-middle argument when needed. A theorem with that parameter can have an empty axiom list. A conditional existential does not supply a constructive witness. Very large propositions are printed using the same semantic functions applied to shared syntax.

Large libraries can be replayed in blocks to limit memory use. [ReplayBlock.exactness](Peanis/Replay.lean) proves that splitting off any number of leading cuts and then checking the remaining proof gives exactly the original checker result, for either theory and every context.

Independent replay checks the actual generated certificate and Lean statement. The CLI requires successful Lean execution and the expected zero-axiom reports. Parsing JSON, matching the requested task, formatting output and executable performance lie outside the general correctness theorems. Keep the task separately, inspect the target and retain the emitted source. Use trusted local projects and toolchains. The CLI has no isolation for hostile workloads.

## Agents and reproducibility

Run `node mcp/server.mjs` over stdio. [MCP setup](docs/mcp.html) covers current per-request metadata and the earlier initialization handshake. The server exposes proof repair, pinned verification, lemma discovery, conservation and PeanisPeanis. It needs no network service or API key.

Run `node scripts/test.mjs` from a fresh checkout for the build, generation checks, adversarial tests, standalone replays and MCP suite. The checked-in sources suffice for a normal Lean build. See [release checks](GOAL.md).

## RH research boundary

Peanis includes **no PA proof of RH and no port of GRH**. The [shorter Lean development](https://github.com/lsernau/grh-lean) covers RH and GRH for Dirichlet L-functions. [MIT’s verification record](https://math.mit.edu/~drew/shortgrh/) identifies the checked statements and their dependencies, including `Classical.choice`. Peanis imports none of those results. [Anthropic’s Rattle](https://github.com/anthropics/rattle) is a potential implementation target. Its AnTT translation and its compiler’s MIR-level guarantees leave the object-theory strength to be checked separately. This release uses Lean directly.

The proposed [PA task](Examples/mertens.json) is motivated by the [Mertens criterion](https://arxiv.org/pdf/1804.08826#page=4). It asks whether for every k ≥ 1 there is a constant C such that, for every n ≥ 1,

```text
|M(n)|^(2k) ≤ C · n^(k+2).
```

[Mertens.lean](Peanis/Mertens.lean) proves that the proposed encoding is closed and first-order. Its finite sequence coding, Möbius function, summation, powers and equivalence to analytic RH still need correctness proofs. Those are separate obligations from finding a certificate. The analysis library provides initial estimates for that work.

## License

Peanis is licensed under the [Apache License, Version 2.0](LICENSE).
The separately installed Lean, HOL4, CakeML and Poly/ML toolchains retain
their respective upstream licenses.

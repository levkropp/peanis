# Peanis v0.0.1 release checks

The replayable artifact consists of the sources, the exact Lean toolchain version and the JSON certificates. A release checkout needs no prebuilt Peanis files, npm packages, Mathlib or network service. Publishing stays with the owner.

## What the five stages establish

1. **Arithmetic library.** The [library](Peanis/Library.lean) resolves names in dependency order, specializes leading number binders and shares repeated references through ordinary cuts. [Protocol.compile](Peanis/Protocol.lean) checks all included declarations in PA, including unused local declarations. The combined certificate is checked again. The final catalog contains 24 elementary arithmetic proofs and 88 further PA proofs.
2. **Automation.** [Automation](Peanis/Automation.lean) generates primitive proofs for simplification, polynomial identities and induction. Rewriting uses capture-avoiding substitution. A 4,096-tick search pass may fail. The only acceptance decision is [Peanis.accept](Peanis/Kernel.lean).
3. **Conservation.** [Conservation.complete](Peanis/Conservation.lean) proves that for every accepted ACA₀ certificate `d` of a first-order formula `p`, some `r` satisfies both `eliminate p d = some r` and `accept .pa p r`. Closure is part of acceptance. `Conservation.correct` checks the domain and result of every successful return. The transformer is total, including when the source has second-order intermediate steps. Set-valued conclusions stay outside the theorem.
4. **Analysis.** The [PA certificates](Peanis/Analysis.json) include signed arithmetic, order, pairing, rational and complex triangle inequalities, product estimates, a series with explicit convergence and Cauchy moduli, and a uniform linearization bound for complex squaring. The separate [existence](Examples/series_existence.json) and [uniqueness](Examples/series_uniqueness.json) proofs for the scaled numerator graph use ACA₀. The [interpretation](Peanis/Analysis/Semantics.lean) identifies the encoded errors with signed integer inequalities for arbitrary inputs. The release includes no RH or GRH proof.
5. **PeanisPeanis.** The [object program](Peanis/Self/Checker.json) and its sort checks yield a [literal ACA₀ formula](Peanis/Self/Program.lean). [Self.agreement](Peanis/Self.lean) proves semantic agreement with the reference checker on all finite inputs. `Self.accept_runs` and `Self.no_junk` cover finite computations and malformed codes. [Self.verify_iff](Peanis/Self/Receipt.lean) characterizes valid receipts. [Self.internal](Peanis/Self/Internal.lean) characterizes the existence of an ordinary ACA₀ proof of each individual checker sentence. These are external Lean proofs. The bounded expansion used by `reflect` does not restrict any of them.

## What to verify

Use Lean 4.33.1 and Node.js 22 or newer. From a fresh checkout with no `.lake` directory run

```sh
node scripts/test.mjs
```

The runner stops on the first failed check. It never cleans an existing checkout. For Lean alone use `lake build` and `lake env lean Audit.lean`.

| Check | Evidence to inspect |
| --- | --- |
| Build and audit | [Audit.lean](Audit.lean) checks the named roots, the 127 rule projections and every theorem in the imported Peanis and Examples namespaces for axiom dependencies. [Tests.lean](Tests.lean) exercises dependencies, diagnostics, binders and theory restrictions. [Raw checker tests](Tests/Self.lean) cover all 127 clauses. |
| Regeneration | The arithmetic, analysis, object checker, CLI grammar, schema and Pages generators run with `--check`. [Incremental tests](scripts/test-inputs.mjs) change each embedded JSON input in a disposable project. |
| Interface | [Interface tests](scripts/test-interface.mjs) compare the executable with the schema, check all 24 example statuses, documentation links and anchors, reject malformed syntax, and submit every generated chart certificate. |
| Library | [Joint replay](scripts/replay-library.mjs) verifies a single closed PA request containing all 112 proofs and 112 aliases. [ReplayBlock.exactness](Peanis/Replay.lean) lets Lean check long chains of cuts in separate blocks while preserving the original checker equation. |
| Automation | [Generated trials](scripts/test-automation.mjs) test true polynomial identities and false variants, then pin and replay expanded arithmetic, induction and rewrite proofs. |
| Conservation | [Conversion tests](scripts/test-conservation.mjs) recover and independently replay PA certificates. Out-of-scope inputs and substitutions of a different task are rejected. |
| Estimates | [Analysis tests](scripts/test-analysis.mjs) replay parameterized and concrete estimates and reject altered precision, cutoffs, graph data and proof tables. |
| Self-verification | [Self tests](scripts/test-self.mjs) execute both theories, replay a large symbolic receipt, verify a separate ACA₀ proof and reject altered computations and pins. |
| Standalone Lean | [Stock replay](scripts/test-standalone.mjs) decodes exported constructor tables independently and compares them with the pinned primitive expansion. It runs every accepted example with the Peanis import path cleared, tests damaged premises and rejects modified theorem statements. |
| Agent transport | [MCP tests](mcp/test.mjs) exercise discovery, initialization, all tools, resources, prompts, numeric input checks, mismatched pins and standalone replays. |

## Interpreting a result

- A proof is tied to its theory and expanded formula. Keep the original task separately. An ACA₀ source with an arithmetic conclusion becomes a PA result only through explicit conversion and verification of the returned PA certificate.
- [Correctness and consistency](Peanis/Correctness.lean) concern the stated calculi. [Translation](Peanis/Translation.lean) proves round-trip and semantic preservation. The negative interpretation is unconditional. Ordinary recovery may take excluded middle as a parameter. The metatheory assumes no classical choice.
- The parser, search strategy, output printer and MCP process are outside the proof of the calculus. Independent replay checks the actual generated file. Resource exhaustion gives no conclusion about a theorem.
- The example named `forbidden` must be rejected. `holes` and `mertens` stay open. None of these is a successful proof.

## Local bundle

The owner can verify a local `peanis.bundle` in a fresh directory without contacting GitHub. Run these commands from the directory containing the bundle.

```sh
git clone --branch main ./peanis.bundle peanis-replay
cd peanis-replay
git bundle verify ../peanis.bundle
git fsck --full --strict
git rev-list --count --all
git log -1 --format="%H%n%an <%ae>%n%cn <%ce>%n%s"
git rev-parse HEAD refs/tags/v0.0.1
node scripts/test.mjs
git status --porcelain
```

Expect one root commit with subject `Peanis v0.0.1`, identical main and tag commit IDs, and an empty status after replay. Verify the bundle hash and commit ID against the separately supplied release pin before publishing.

# Peanis: first-order consistency and Gödel's second incompleteness theorem

An isolated, source-only metatheory companion. The main Peanis package remains on its own Lean 4.33.1 toolchain; this directory uses official Lean 4.37.1 and Foundation's concrete canonical arithmetic presentation. It does not modify the Peanis proof language, checker, or object-theory axioms.

## Checked results

The exact original number-coded checker consistency sentence is

```lean
Peanis.Self.FirstOrderTrace.Formula.conPA
```

The final proof in `bridge-src/PeanisBridge/TraceGodelII.lean` includes:

```lean
PeanisBridge.TraceGodelII.weakBaseConsistencyImplication :
  𝗜𝚺₁ ⊢ PeanisBridge.closedTau Peanis.Self.FirstOrderTrace.Formula.conPA 🡒
    ↑(FFL.FirstOrder.Theory.consistent 𝗣𝗔)

PeanisBridge.TraceGodelII.peanisConPAUnprovable :
  ¬Peanis.Derives Peanis.Theory.pa [] Peanis.Self.FirstOrderTrace.Formula.conPA
```

The first result is the **one-way implication required for Gödel II** in the weak base IΣ₁. Every coded canonical PA derivation in every IΣ₁ model, including nonstandard coded derivations, gives a checked Peanis numerical proof witness; all ten derivation rules are verified. In particular, the previously unfinished free-variable shift is now handled by a genuine proof transformation: model-finite universal closure followed by exact, repeated specialization.

The second result is a **metatheorem of external stock Lean**, not a proof of consistency inside PA. A theorem conditional on canonical PA consistency is also included; the unconditional external result uses the standard natural-number model. The final five named declarations use only standard host Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. There are no custom axioms or `sorryAx` in that transitive axiom audit. The earlier standard-model trace predicate soundness/completeness is separate. This companion does not claim a two-way internal equivalence of the arbitrary coded proof predicates, nor does it add PA proof coverage to Peanlib.

## Exact pins

- Official Lean 4.37.1, compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Foundation commit `89dd1fd6292803770184e2ba6c4dc6af65bcbef9` (concrete PA and Gödel II, no assumed PA-definability axiom).
- Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` plus twelve additional pinned Mathlib/Foundation dependencies and doc-gen4 in the Foundation manifest. All fourteen exact dependency commits are recorded.
- Exact historical Peanis source snapshot `47e10a1be2d576d62ef592995adc750e3768c629`. The object theory sources are bundled unchanged for stable verification, not imported from a changing parent repository. At public Peanis revision `152a31c5654e54be05be78bb7051926ab29c3ff3`, all 22 existing Peanis source files in this dependency graph match the raw public Git blobs byte for byte (including Syntax, Kernel, Correctness and Model); 14 first-order trace/arbitrary-model source modules were not yet in that public revision. See `evidence/public-core-comparison.json`.

## Build and replay

From this directory, with the pinned Lean toolchain installed:

```sh
lake build +PeanisConPAAudit:elabArts
```

`lake-manifest.json` pins Foundation and its dependency revisions. Use the committed lock rather than regenerating it from floating branch names. Do not substitute a newer Foundation or Mathlib without a fresh verification.

For a narrower existing Foundation checkout, use the independently tested replay driver instead. Check out the exact Foundation revision and all dependencies in `pins/lake-manifest.json`, fetch the 52 listed targeted Mathlib modules plus `Mathlib.Data.Nat.Sqrt` and `Mathlib.Data.Nat.ModEq`, and fetch the pinned Foundation revision map:

```sh
lake exe cache get $(cat /path/to/this/directory/pins/mathlib-imports.txt) Mathlib.Data.Nat.Sqrt Mathlib.Data.Nat.ModEq
LAKE_CONFIG=lake-cache.toml LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
  lake cache get --rev=89dd1fd6292803770184e2ba6c4dc6af65bcbef9 --service=ffl \
  --repo=FormalizedFormalLogic/Foundation --package=Foundation --mappings-only
LAKE_CONFIG=lake-cache.toml LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
  lake build +Foundation.FirstOrder.Incompleteness.Definability:elabArts \
  +Foundation.FirstOrder.Incompleteness.Second:elabArts
```

Then run from the companion root:

```sh
python replay.py /path/to/foundation --rebuild
```

The driver checks all fourteen dependency commits, the exact Lean compiler, and all 138 local import-chain modules; it builds stock artifacts into the ignored `bridge-rebuilt/` directory, imports the final theorem, and requires the five exact axiom-audit results. The included `evidence/audits/stock-4.37.1-final.log` records the original successful stock audit. An independent clean rebuild of all 138 source dependency modules, using no recovered local compiled artifacts, also passed on official Windows Lean 4.37.1; see `evidence/audits/clean-stock-4.37.1-rebuild.log` and `evidence/clean-rebuild-summary.json`. See NOTICE.md for licensing and provenance.

The normal Peanis build from the repository root is unaffected.


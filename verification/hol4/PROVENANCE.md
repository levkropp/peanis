# Source provenance

The archived independent checker was developed alongside Peanlib. The
actual initial six HOL4 soundness theories and later actual CakeML
TextIO source proof are published in:

* [Peanlib dedicated-checker/cakeml-hol4-checkpoint](https://github.com/levkropp/peanlib/tree/7217a644b6987ccb851392e3bc31b2d4c7c062fb/survey/dedicated-checker/cakeml-hol4-checkpoint).
* [Peanlib dedicated-checker/cakeml-textio-source-proof](https://github.com/levkropp/peanlib/tree/7217a644b6987ccb851392e3bc31b2d4c7c062fb/survey/dedicated-checker/cakeml-textio-source-proof).

All thirteen inherited theorem source files and original TextIO audit
script in this directory were compared as Git blobs against the exact
published second checkpoint: **14 of 14 identical source objects**.
Source bytes were not regenerated or weakened. The source paths are
organized under model and application here. The earlier full AST extraction
and logs remain in the companion repository, which avoids duplicating a
large generated AST text file in this source-only integration.

The newly added shared-rule schema/generators, Lean structural transport
and canonical byte equations, HOL exact acceptance and shared-rule
theorems, and strict audits extend that checked source. The generated
constructor table is compared to the actual archived HOL typed clauses,
not an example fixture. The shared generated checker AST is independently
proved equal to the actual HOL checker and, after constructor-preserving
transport, to the actual Lean Peanis PA checker.

## Pinned upstream dependencies

* [HOL4](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f)
  standard kernel.
* [CakeML v3757](https://github.com/CakeML/cakeml/tree/fdca1b784d46507b099f2641e32f013a042aacc4)
  official source, companion HOL4 above.
* [Poly/ML 5.9.2](https://github.com/polyml/polyml/tree/4557554077078decce4ce5f90da00a713cfc32e4),
  configured with `--enable-intinf-as-int`.
* [Lean v4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6).

The previously archived `textio-manifest.sha256` records exact source
and AST hashes, including upstream TextIOProg and TextIOProof source.
The repository manifest `SHA256SUMS` records the actual integrated
sources, specification, scripts and audit evidence (no compiled objects).
The historical checkpoint notes describe the compiler research boundary;
they do not supersede the current decision theorem matrix.

These are original project verification sources and references to external
libraries. No upstream source trees, compiler binaries, or compiled proof
objects have been copied into this integration. The original upstream
licenses and provenance continue to apply to the separately installed
dependencies.

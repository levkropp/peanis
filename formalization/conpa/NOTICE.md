# Notice and source provenance

This isolated companion to Peanis is licensed under Apache License, Version 2.0. The proof files are included as exact source bytes; no source-line licensing header was added during the verification replay, so the audited source digests remain valid.

- Peanis source snapshot and proof language: Lev Kropp / Peanis contributors, historical Peanis commit `47e10a1be2d576d62ef592995adc750e3768c629`. The snapshot is present solely as the exact object-language source being verified, under the separate modern metatheory toolchain. It is not a replacement for the root Peanis compiler.
- Original Peanis bridge proof modules under `bridge-src/PeanisBridge/`: Peanis project verification work.
- Foundation: Formalized Formal Logic contributors, Apache-2.0, exact upstream revision `89dd1fd6292803770184e2ba6c4dc6af65bcbef9`. Its formal arithmetic syntax, recursors, first-order completeness, and Gödel-II development are imported. Some bridge source constructions follow corresponding Foundation proof patterns. Upstream copyright and license text preserved in `licenses/Foundation-Apache-2.0.txt`.
- Mathlib: Mathlib contributors, Apache-2.0, exact revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, solely via Foundation dependency; all additional dependencies remain at Foundation’s exact pinned manifest.
- No compiled artifacts or third-party cache binaries ship in this source-only companion. They are obtained from official pinned sources/cache during reproducibility runs.

The final theorem is an external Lean metatheorem. No new axiom is added to Peanis PA.


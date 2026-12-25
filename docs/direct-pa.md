# Direct PA replay candidate (unreleased, not production)

The default command and existing v0.0.1 receipt contract are unchanged.
This research candidate adds optional task-pinned modes:

    peanis verify-direct FILE TASK
    peanis emit-direct FILE TASK

The original immutable-task check remains exact in normalized theory and
formula. Both files are mandatory. The candidate proof data are untrusted.
A valid proof of a different theorem, malformed request, hole or missing
task is rejected. Keep original task and submission bytes, SHA256 hashes
and generated standalone source in the outer receipt ledger; the CLI
binds their exact normalized task meaning, not a claimed cryptographic ID.
The response includes the normalized goal, checked theory and task pin
status. Exact Mathlib import/source bridge audits remain independent.

For closed PA goals without special estimate obligations, construct the
same shared target/certificate tables as the legacy emitter. Decode the
actual elaborated safe monomorphic Form and Proof definitions as only
recognized Peanis constructor applications and Nat literals. No arbitrary
Lean code or compiled Boolean result is accepted as proof. Produce a
shared direct Derives .pa [] target proof term via an untrusted generator;
official stock Kernel.isDefEq checks the emitted type against actual
Replay.target and official stock addDecl kernel-checks the actual proof
value. Require zero axioms for directProof, scoped/first-order paProof,
paSound, paConsistent and both semantic exports. The proof generator need
not be trusted for soundness; stock Lean is the same trust anchor as
legacy replay. Expression hashing/sharing is merely a performance aid.

The JSON successful direct result labels:

- engine: direct-stock
- receiptSchema: peanis/direct-pa/v1
- verifiedBool: false
- taskPinned: true, kernel: true, ok: true

The standalone source header also identifies that schema. In this schema
Replay.verified (the certificate-specific Boolean accept theorem) is NOT
produced. Instead the same substantive scoped, first-order, PA consistency,
derivability, semantic soundness and exported theorem statements are
checked directly. It is not legacy receipt compatible. Before adopting it
in Peanlib, introduce an explicit new ledger/gate version that verifies
these exact PA and source-bridge statements, task/proof/source identity
and zero axioms, never silently labels it as the old receipt form.
Existing pinned v0.0.1 receipts and production stock gate remain untouched.

If direct input is unsupported (ACA0 or special estimate evidence), or its
stock replay fails, verify-direct falls back to the ordinary stock verifier
with explicit engine legacy-stock-fallback, receiptSchema peanis/legacy/v0,
and verifiedBool true only if the legacy gate succeeds. ACA0 remains ACA0,
not a PA result, and is not eligible for Peanlib PA credit. emit-direct
emits labelled legacy source for those unsupported cases. There is no
silent theory switch. Failed direct replay transcripts are kept with
fallback response. Experimental subprocesses are limited to 4096 MiB.

Source file changes: Peanis/Direct.lean contains the separate untrusted PeanisMeta.Direct namespace, constructor-data and
hash-consed emitter; Peanis/Export.lean adds separate sourceDirect;
Main.lean adds optional commands; Peanis/Interface.lean distinguishes
complete direct stock audits; Tests/Direct.lean tests the exact proof and
rejects holes, wrong goals, non-data expressions and incomplete audit
transcripts. Peanis/Kernel.lean, all original PA metatheory, and Audit.lean unchanged. The untrusted metaprogram has a separate standard-metatheory-only generated-theorem audit in Tests.Direct; its actual emitted PA proof closure is always strictly zero axioms.

No release, push, production pin change or slean trust claim. Stock-only
direct checking is the intended potential Peanis v0.0.2 path. A future
faster kernel must independently prove its relevant implementation
acceptance soundness; performance tests alone do not change that boundary.
## Downstream Peanlib receipt migration (proposal only)

The current Peanlib tools/records.mjs audit and tools/premise.mjs are
deliberately legacy-only: they expect Replay.verified, append PA.lean.inc,
require the exact two legacy imports and match the legacy export proof
syntax. Do NOT relax these checks or reuse old reportReplay for direct data.

A separate version-dispatched reportDirectReplay is appropriate only after
Peanis release/pin approval. It should require all of:

- exact direct-pa/v1 schema, direct-stock engine, verifiedBool=false,
  official Lean 4.33.1 and exact new approved checker pin;
- successful kernel/ok, empty issues, checked theory PA, exact normalized
  source/task/goal binding, immutable input task and proof bytes, proper
  proof and emitted standalone SHA256 hashes;
- no appended PA.lean.inc (direct source already defines these theorems);
  exact pinned allowed imports Lean.Elab.Command, Lean.Util.CollectAxioms,
  Std.Data.HashMap; retain no sorry/admit/native_decide/choice/axiom gate;
- exact standalone and verification stdout audit lines for directProof,
  paProof, paSound, paConsistent, exportedNegative, exported, all zero axioms
  and no extra stdout/stderr; directProof must have exact
  Derives .pa [] target and paProof exact scoped/firstOrder/Derives type;
- distinct direct export premise parser: exact negative body
  (Peanis.negative_iff target Peanis.emptyEnv).mp (paSound Peanis.emptyEnv);
  ordinary body exportedNegative when statement equal, otherwise
  (Peanis.translation_iff em target Peanis.emptyEnv).mp (paSound Peanis.emptyEnv)
  with the same explicit excluded-middle premise as legacy;
- unchanged exact Mathlib source-import/type-dependency/equivalence gate
  and independently replay every new proof before adding coverage credit.

The prototype intentionally does not modify any current Peanlib file or
reportReplay behavior. Fallback remains old schema and ordinary receipt
procedure, never PA credit for ACA0. The new schema is an explicit migration,
not evidence that the certificate-specific legacy verified Bool theorem
was proved; it is deliberately absent.
## Certificate-specific stock path (future v0.0.2 candidate)

The experimental `verify-fast FILE TASK` mode selects the original
stock receipt for small primitive certificates (under 256 nodes) and
the exact certificate-specific stock path on larger PA certificates
with no additional estimate. `verify-checked FILE TASK` forces the new
path for any supported PA certificate. Neither uses slean. The
corresponding `emit-fast` / `emit-checked` commands are task-pinned.
If the verification falls back, use its explicitly returned
`emitCommand` (the original `emit` command for a legacy receipt).
Do not silently treat a new schema as the old replay format.

The new receipt schema `peanis/checked-pa/v1` returns engine
`certificate-stock` and `verifiedBool: true`. Its unchanged constructor
tables are decoded, hash-consed and reconstructed exactly. Each
certificate constructor has an independently stock-checked,
zero-axiom theorem for its original `check .pa Γ goal cert = true`
judgment. The metaprogram builds these proofs and the exact top-level
`accept .pa target certificate = true`; the stock kernel checks
the ACTUAL proof value at the exact original type. The proof producer
is untrusted. The six original receipt theorem types are independently
matched: verified, paProof, paSound, paConsistent, exportedNegative,
exported. Their saved theorem closures must be zero axioms and the
standalone audit reports exactly those six lines. The normal legacy
`verify` / `emit` commands remain unchanged until full release adoption.
This is an isolated stock-only research candidate, not a published
release or a production Peanlib pin update.

The subsequent linked-stock candidate factors the exact same proof body into\n two renderings: the first stock verification imports the already-built\npinned checker support; the independent emitted standalone embeds that\nsupport from source. The tested proof body is identical byte-for-byte.\nThe result declares verificationSource: linked-stock-v1. Standalone\nverification and exact fresh Mathlib imports remain required.\n
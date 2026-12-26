# Independent HOL4 / CakeML verification of Peanis PA

This optional development checks the **primitive first-order PA kernel** independently
of Lean. It includes a shared finite checker specification, an actual HOL4
implementation and PA soundness proof, a proof-producing HOL-to-CakeML
translation, and the corresponding stock-Lean implementation equivalence.
It does not replace the normal Peanis CLI, stock Lean receipt path, or Peanlib
source-bridge verification. It is not a verification of the official Lean binary.

## What is the same?

The common decision [rule AST](spec/check-rules.json) has thirteen cases, the
same ones as [Peanis/Kernel.lean](../../Peanis/Kernel.lean). The
[wire constructor schema](spec/wire-schema.json) specifies all 31 constructors
for terms, formulas, arithmetic laws and proof certificates. The generators
[gen_rules.py](spec/gen_rules.py) and [gen_wire.py](spec/gen_wire.py) generate
the actual independent Lean reference equations. The first also generates
HOL reference equations which HOL4 proves equal to its existing checker;
the second mechanically compares **every** typed constructor case and arity
against the unchanged, previously verified HOL implementation.

The separate Lean [SharedPA.lean](lean/SharedPA.lean) interpretation has
its own four inductive data types, not aliases for Peanis data types. Its
constructor-preserving transport maps have structural inverse theorems, and
its operations commute with Peanis' native operations: term substitution,
number and set lifts, simultaneous formula substitution, instantiation,
number-variable shift and induction step, scope, first-order and arithmetic
tests, law claims, structural equality and context membership. The
primitive HOL equations are explicitly mirrored here; this is not an
import of the HOL meta-language into Lean. The generated decision
equations and verified local transport are a common-source connection,
not a theorem in one prover that its own logic is identical to another
prover's logic.

In stock Lean, for **every** independent certificate, formula and context:

```lean
HOLPA.check_exact (d : HOLPA.Cert) (g : List HOLPA.Fm) (goal : HOLPA.Fm) :
  HOLPA.check d g goal =
    Peanis.check .pa (g.map HOLPA.Fm.toLean) goal.toLean d.toLean

HOLPA.acceptance_refinement (p : Peanis.Form) (d : Peanis.Proof) :
  HOLPA.accept (HOLPA.Fm.ofLean p) (HOLPA.Cert.ofLean d) =
    Peanis.accept .pa p d
```

Both have **zero axioms**, as do the syntax and substitution transport
theorems. The older independently developed [PortReference.lean](lean/PortReference.lean)
also rechecks its direct PA specialization, acceptance equality and accepted
derivation against the actual Peanis source at the current public baseline.
The checker accepts PA certificates only. The three set-rule branches are
rejected. Set syntax is represented to ensure the entire finite primitive
certificate API is covered; a successful theorem must be closed and
first-order. This does not prove ACA₀ checking, search, library expansion or
conservation.

## Theorem matrix

| Layer | Actual checked theorem(s) | Precise guarantee |
| --- | --- | --- |
| Lean structural transport | `Tm.roundtrip`, `Fm.roundtrip`, `Cert.roundtripLean`, `ts_exact`, `fs_exact`, `eq_exact`, `hyp_exact`, `induction_exact` | Independent syntax and operations agree under constructor-preserving transport. Zero Lean axioms. |
| Lean kernel decision | `HOLPA.check_exact`, `accept_exact`, `acceptance_refinement`; `PAReference.check_exact`, `accept_exact`, `derivable_of_accept` | Universal equality with actual Peanis PA checker on finite AST input, not just soundness or examples. Accepted direct PA proofs derive the exact goal. Zero Lean axioms. |
| HOL structural decision | `peanisSharedRulesTheory.shared_check_exact`, `shared_accept_exact`, `shared_check_fn_exact`, `shared_accept_fn_exact` | Shared generated rule decision equals actual HOL checker on every finite AST, including context and syntax guards. |
| HOL PA soundness | `check_sound`, `accept_sound`, `derives_valid`, `accepted_nat_valid`, `bytes_nat_valid` | Acceptance implies PA derivability and validity in the natural-number model; seven arithmetic laws and nine PA inference rules. Standard HOL foundations, no additional explicit axioms or external/cheat oracle tags. |
| HOL wire and target | `rows_acceptance_exact`, `bytes_acceptance_exact`, `authorized_bytes_acceptance_exact`, `authorized_shared_decision_exact`, `wrong_target_rejected` | Exact decision iff the actual typed decoder selects the expected accepted AST; malformed or non-authorized roots cannot produce that acceptance. |
| HOL optimized decoder | `decode_fast_refines`, `select_fast_exact`, `verify_fast_exact`, `verify_generic_exact` | Persistent-map decoder gives exactly the original list-table decision. Separately bound authority prefix gives the actual expected target, not a self-authorized target. |
| Lean canonical wire | `HOLPA.Wire.rows_acceptance_exact`, `bytes_acceptance_exact`, `against_acceptance_exact`, `generic_acceptance_exact`, `record_exact` | Under the explicit common wire interpretation below, native stock Peanis and independent reference give identical decisions (including rejection) for every input to the **new** Lean wire parser, not just successful examples. Wire case-decoder proofs use standard Lean `propext` metatheory; it is not a hypothesis or law in a PA certificate. |
| CakeML source translation / I/O | `check_certificate`, `accept_certificate`, `record_text_certificate`, `record_text_bytes`, `pa_main_spec`, `io_declaration_state`, `io_program_parser_input` | Proof-producing translation of actual HOL checker functions and exact modeled source TextIO behavior, including full application AST and logical parser-input relation. |
| Actual translated shared checker | `shared_check_certificate`, `shared_accept_certificate` | Rewrite the actual proof-producing CakeML function certificates by universal equality with the generated shared checker. The exact source-graph reload/reproof has zero hypotheses, normal DISK_THM tags and no extra explicit axioms. |
| Host record | `generic_host_sound` | With independently authenticated expected target, successful exit and matching complete output record entail derivability and Nat truth in the specified model. |

See [fresh HOL model tags](evidence/hol-model-fresh-audit.log),
[Lean AST proof audit](evidence/lean-SharedPA-rebuild.log),
[Lean wire proof audit](evidence/lean-SharedWire-rebuild.log), and
[the actual application source theorem reload](evidence/hol-actual-textio-reload.log), and
[the shared-rule translator reproof in that exact graph](evidence/hol-actual-shared-application-reload.log).
For HOL, “no extra axioms” means the stored theorems have no hypotheses,
normal `DISK_THM` markers, no extra explicit axiom tags and no external/cheat
oracle tags in the standard HOL4 kernel; standard HOL foundations remain
trusted. No HOL assumption is introduced into an accepted Peanis PA theorem.

## Direct canonical certificate wire format

This is the independent checker's **M12-CONSTRUCTOR-1** format, not the
historical Peanis JSON protocol:

```text
M12-CONSTRUCTOR-1 8
C 1
C 6
A 1 0
A 2 0
C 11
A 4 0
C 20
A 6 5
T 3
P 7
```

This is the closed formula `0=0` and its reflexivity certificate. The exact
grammar operates on bytes (represented by natural numbers in the models).
Each line ends with LF (10); fields are separated by exactly one ASCII
space. Integers are nonempty ASCII numerals with no leading zero except
the single digit 0, arbitrary mathematical natural numbers, no sign.
The count must be at most 2,000,000. Then exactly that many rows appear:

* `N n`: natural literal.
* `C t`: constructor number 0–30 from the checked schema.
* `A f a`: apply an already encountered pending constructor to an already
  encountered typed value. Both references strictly precede the current row.
* Exactly one `T i` formula root and then `P j` certificate root; both
  indices in range. A final LF is mandatory, and no extra bytes are allowed.

Unknown tags and non-prior references reject the graph. A well-indexed
but ill-typed constructor application yields no value at that row; an
unused failed typed row does not in itself authorize anything, and is not
claimed to cause global rejection. Only actual typed formula/proof roots
can reach the checker. No stored Lean proof objects, functions or code
are imported through the protocol.

For reusable authorization the proof is preceded by an independent
`M12-TARGET-1` prefix, with the same row grammar but only tags 0–10
(term/form constructors), a single `T` root, no `P` root, and a complete
canonical byte representation. Its selected formula must be closed and
first-order. The selected formula in the proof stream must be exactly the
expected one, with structural equality, not merely a provable formula.
The caller must independently authenticate the authority stream as the
intended normalized task. Attacker-chosen authority bytes are not
self-authentication.

The HOL parser equations and new Lean [SharedWire.lean](lean/SharedWire.lean)
parser are concrete byte-oriented versions of the same explicit protocol
and constructor table; their respective universal theorems establish the
decision relation in each logic. The external translation between their
byte/parser semantics, including a theorem tying the **historical Peanis
JSON emitter/decoder** to this canonical wire stream, is not established
by these results. The supported common domain is the explicit primitive
canonical syntax and its interpreted typed row graph. Do not infer
interchangeability of arbitrary existing Peanis input bytes, CLI behavior,
or process binaries from the AST equivalence. A fully end-to-end
cross-environment byte-transport theorem remains a separate obligation.

Optional tiny diagnostic fixtures in [fixtures](fixtures/) cover a valid
zero-equality proof, a different valid theorem rejected against the
wrong expected target, a hole, and malformed final framing. The universal
theorems above do not rely on these test cases.

## Verified encoder from actual primitive Peanis syntax

[Encoder.lean](lean/Encoder.lean) defines a canonical postorder tree expansion
of all 31 typed constructor tags. Children occur earlier than their application
row, even when the source contains repeated subtrees. The encoder does not yet
intern repeated subtrees; this is a correctness/reference path rather than a
throughput claim. The encoded row count is bounded to 2,000,000 independently
for the authority and certificate stream. Decimal fields are unbounded natural
numbers at the specification level.

The new stock-Lean theorems are universal, not successful-fixture tests:

* `graph_select`: decoding the actual generated constructor rows recovers
  exactly the original independent formula and proof under constructor
  transport, including holes and set-rule syntax.
* `certificateBytes_parse`, `certificateBytes_accept`: for every bounded
  generated graph, strict canonical byte parsing recovers its exact roots
  and checking agrees with the actual `Peanis.accept .pa`.
* `authorityBytes_exact`, `authorityPrefix_parse`: the separately encoded
  closed first-order target is recovered exactly; a following certificate
  stream is preserved, not used to choose the authorized target.
* `certificateBytes_against`, `combinedBytes_exact`, `encode_exact`:
  whenever the bounded encoder returns authority and candidate bytes, the
  resulting decision is exactly
  `decide (goal = expected) && Peanis.accept .pa goal proof`.
  A different valid theorem therefore cannot satisfy the specified task.

The new encoder and all of these theorems use only standard Lean metatheory
`propext` and `Quot.sound`; no `Classical.choice`, no extra axioms, and no
admitted proof. The historical independent checker equivalence at the
primitive AST layer remains zero-axiom. The PA certificates themselves have
not acquired additional laws. See the
[encoder axiom audit](evidence/lean-encoder-audit.log).

### Existing Peanis examples exported and checked

[EmitWire.lean](lean/EmitWire.lean) is an optional diagnostic adapter: it
uses actual `Peanis.Protocol.parse` to expand existing Peanis JSON requests,
takes a separate trusted task file, rejects a different goal or non-PA
request, then passes the actual expanded primitive `Request.goal` and
`Request.cert` into the proved encoder. It checks the stock and wire
decisions, enforces the cap, writes both files and checks literal byte
readback. It is not installed as a new production CLI. The historical JSON
parser, expansion process, and runtime filesystem adapter are not claimed
formally verified by the new theorems.

The checked-in [fixtures](fixtures/encoder/) reproduce the existing
`Examples/reflexivity.json` and `Examples/zero_add.json` induction proof
against independent task files (5/10 and 15/182 authority/proof rows).
The native stock and Lean reference decisions both accepted. In addition,
[EncoderFixtureAudit.sml](model/EncoderFixtureAudit.sml) independently
constructs HOL kernel theorems for the actual emitted reflexivity bytes:
the strict certificate parser, the strict authority parser and exact target
`PEq PZero PZero`, the selected exact primitive certificate
`PLaw (PRefl PZero)`, and the generic acceptance decision. It constructs
the exact parser equality compositionally from the existing HOL source
equations and actual byte vectors read from the files. All five audits have
zero hypotheses, normal DISK_THM and no extra axiom tags, as recorded in
[the HOL log](evidence/hol-encoder-fixtures.log).

The earlier HOL-derived CakeML research executable was independently run
against both emitted fixtures, including complete host receipt comparison.
It accepted both; wrong valid target/proof, truncation, and a noncanonical
leading zero were rejected. [Diagnostic results](evidence/encoder-cakeml-fixtures.log)
and [optional replay script](spec/test_emitted_cakeml.py) are included.
This executable diagnostic is not a compiler or machine-code theorem.

The usual `verify.sh lean` reproduces and compares the actual emitted files,
and `verify.sh model` rechecks the exact HOL fixture theorem. The cross-prover
general statement is still a common explicit grammar plus independently
verified local models, not an internal formalization of HOL syntax and
semantics inside Lean. Universal equality between the two distinct
proof-assistant implementations on arbitrary bytes, beyond the respective
local roundtrips and checked shared specification, is not claimed.

## Actual CakeML I/O source theorem

The archived, proof-producing [peanisTextCoreScript.sml](application/peanisTextCoreScript.sml)
translates the verified functions themselves. This is not a handwritten
CakeML checker presumed correct. The actual program from
[peanisTextIOSpecScript.sml](application/peanisTextIOSpecScript.sml) is proved
under the official `TextIOProof` characteristic-formula semantics:

```text
stdin_content iofs = SOME text ⇒
  app p pa_main_v [uv] (STDIO iofs)
    (POSTv rv. &UNIT_TYPE () rv *
      STDIO (add_stdout (fastForwardFD iofs 0)
        (record_text (implode text))))
```

`record_text_bytes` gives the exact byte record (not just the accept flag).
For acceptance it is the fixed `ACCEPT-PA-AUTH-1\n` header, the exact
entire authenticated-target and supplied-proof input bytes, and the
fixed `END-PA-ACCEPT-1\n` trailer. Rejection returns
`REJECT-PA-1\n`. The host contract compares the **complete** expected
record and requires successful process exit. A resource-limited emission,
truncated prefix or receipt for other input does not satisfy this contract.

The actual program AST, including the main call, is saved by
`peanisTextIOASTTheory.io_main_program_def`; `io_program_parser_input`
is the logical serialization/parser relation. The previous full AST text
extraction (not a binary) is published in the linked Peanlib provenance
packet; SHA-256 `af63e94ed87d2e5eeaa661a8e911bd8a9b0d53d825b275d5db5fb39b8813bd77`.
Its source was reproduced byte-identically here.

**No native executable guarantee is claimed.** A future application
machine theorem must connect the exact program AST to the actual
compiler-output theorem, instantiate the official compiler correctness
and installation assumptions, and bind exact installed code/data and
FFI/platform/loader/host transport. The verified nature of CakeML's
compiler alone does not prove that any executable is this exact
application. Nor do the source proofs verify the Lean compiler, HOL
runtime, OS, or hardware. No compiler binary or compiled proof object is
distributed here.

## Reproduce independently

Source pins:

| Component | Exact revision |
| --- | --- |
| Peanis public baseline | `0635186e36a48abecdb8b6631ecef31db10b353a` |
| Lean toolchain | official v4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| HOL4 paired with CakeML release | `b92a6db59ff2b41870fb3481adec0323bdb8803f` |
| CakeML release v3757 | `fdca1b784d46507b099f2641e32f013a042aacc4` |
| Poly/ML v5.9.2 | `4557554077078decce4ce5f90da00a713cfc32e4` |

HOL and CakeML source pins are the official companion release, not a modified
kernel. The original HOL proof was designed against Peanis
`eeb77c79c5cb80abfa709301af9cc02f0c346081` and is reconnected to the
current baseline's **actual** PA kernel by the Lean transport theorems.
No third-party source tree or binary is vendored. HOL4, CakeML and Poly/ML
retain their own upstream licenses.

Existing official source builds can be used, or build pinned Poly/ML
with `--enable-intinf-as-int`, then configure/build pinned HOL4 with its
standard kernel:

```sh
# In the pinned HOL4 source tree, with pinned Poly/ML on PATH:
poly --script tools/smart-configure.sml
bin/build --seq=tools/sequences/upto-hol --no-helpdocs --selftest=0 -j1
```

From the Peanis root, with the pinned Lean toolchain and built stock Peanis:

```sh
lake build
verification/hol4/verify.sh lean
```

For the independent HOL model (no CakeML build required):

```sh
HOL4_ROOT=/path/to/pinned/HOL verification/hol4/verify.sh model
```

For the optional actual CakeML application source proof, build the pinned
CakeML `misc/cakeml-heap` and the required official `TextIOProofTheory.uo`
and associated translator/basis dependencies using the matching HOL4.
The helper builds the project-local proof sources with `Holmake -j1`;
it does not download, bootstrap or build a full compiler theorem.

```sh
# With pinned Poly/ML and HOL4 binaries on PATH:
(cd /path/to/CakeML/misc && Holmake -j1 cakeml-heap)
(cd /path/to/CakeML/basis && Holmake -j1 TextIOProofTheory.uo)
HOL4_ROOT=/path/to/HOL CAKEMLDIR=/path/to/CakeML verification/hol4/verify.sh application
```

The application proof is substantially heavier than the independent HOL
model. The previous full pinned source-level TextIO proof was successfully
built and its eight theorems reloaded in the original checkpoint. A fresh
application rebuild in the integration environment was interrupted by the
OS (exit 89 / Killed, during translator type processing under concurrent
resource pressure). We therefore retain the actual prior proof artifacts'
reload audit and exact published source hashes, not a claim of a newly
completed full rebuild. The generated
[application equivalence script](application/peanisApplicationEquivScript.sml)
is also backed by a separate [read-only reproof script](application/ReplaySharedInCheckpoint.sml)
executed against the exact original compiled application graph. That actual
run checked all 14 theorem identities (including both newly rewritten
CakeML function certificates and the eight TextIO/host theorems) with
zero hypotheses, normal DISK_THM tags, and no extra explicit axioms. The
new standalone application theory was not freshly compiled in this resource-limited run. The source-only reproduction commands above are
the independent path on an adequately resourced host.

See [provenance](PROVENANCE.md) for archived and new theorem/source identities.

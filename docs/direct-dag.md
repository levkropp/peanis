# Peanis v0.0.4 direct DAG format and trust boundary

The direct byte checker and its acceptance-to-PA soundness theorem are expressed
in Lean and checked by official stock Lean 4.33.1. Direct runtime acceptance is
separate from independent standalone stock proof replay. The CLI keeps the
original V3 proof and transport commands compatible.

## User commands

```
# Existing V3 accepted proof producer; optional independently audited stock replay as before.
lake exe peanis emit-checked proof.json task.json > Replay.lean
lake exe peanis encode-dag Replay.lean proof.pc4
lake exe peanis check-dag proof.pc4 task.json
# Independent PNC transport; use packetSHA256 printed by encode-dag or dag-compress.
lake exe peanis dag-compress proof.pc4 proof.pnc brotli
lake exe peanis check-dag-packed proof.pnc task.json <PC4_SHA256>
```

`encode-dag` is an **untrusted deterministic producer** reading existing V3 shared serialization, not a verifier; it emits typed shared DAG rows without expanding the primitive proof tree. If the original input or its exporter is very large, the existing one-time producer can still be expensive. Reusable PC4 packets avoid repeated legacy proof elaboration/reconstruction in direct checking. The new Node encoder was independently byte-compared against all seven PC4 packet fixtures from the prior measured Python encoder. No reliance is placed on the encoder's correctness for mathematical soundness. There is no formal reverse completeness/result that every old proof is encodable under fixed resource budgets.

`check-dag` requires the **separate explicit task** `['pa', formula, '?']` in JSON, constructs the exact normalized `Peanis.Form` by stock `readForm` after a bounded supported-notation preflight, and rejects open, non-PA/set or unsupported tasks. The independently supplied formula and the packet target are compared structurally, and every reachable rule uses its exact ordered context and conclusion. No packet-selected target, legacy `Proof` tree, `Protocol.proof`, automation, simp, theorem lookup, or raw Lean program is executed during direct verification. Existing task notation supported here is literal/variable/zero/succ/add/mul/pair and ordinary PA `bot, =, le, lt, imp, and, iff, all, not, ex, ind`. Other notation such as named `mertens` or analytic macros can be normalized separately to explicit PA syntax first; no silent broadening. The task file itself is caller-pinned (immutable external artifact); the packed wrapper additionally requires the independently retained packet SHA-256 and native PNC's bounds/integrity checks.

New direct success reports `ok:true`, `kernel:false`, `engine:"direct-dag-runtime"`, `taskPinned:true`, exact memo-key count and row count. This explicitly means **compiled runtime acceptance**, not an independent standalone stock replay or a formal native executable correctness proof. `Peanis.Compressed.RelativeWire.acceptRelativeBytes_correct` states that true acceptance by the pure byte checker implies `Derives .pa [] target`, and the prior exact stock Lean 4.33.1 audit reported zero axioms. The new CLI's task normalization and file IO are separate runtime adapters. Brotli only decompresses bounded PC4 bytes; all semantic checking is done by the pure checker; there is no claimed theorem about Node/zlib's native executable. Existing `verify*`, `check`, compressed JSON proof commands and receipt schemas are unchanged. No direct command emits evidence that can substitute for existing full original-source stock gates.

## Bounds and failure

Default direct config: 64 MiB PC4 input, term/form/proof rows 1M each, exact memo keys 2M, proof depth 8192, variables 1M, syntax bound 1M, context depth 100k, context syntax bound 1M, 2 MiB task, task JSON/constructor depth 1024, target syntax cost bound 1M. The parser also has a fixed 10-byte canonical varint bound. An optional fourth argument is a separate bounded JSON config file, positional and explicitly versioned:

```
["peanis/direct-dag-limits/v1",67108864,1000000,1000000,1000000,2000000,8192,1000000,32000000,100000,32000000,2097152,1024,1000000]
```

Fields in order: packetBytes, termRows, formRows, proofRows, checkKeys, depth, maxVariable, maxSyntax, maxContextDepth, maxContextSyntax, taskBytes, taskDepth, taskSyntax. Positive numeric values only, strict arity and hard maxima in CLI. Increasing two syntax caps to 32M as in this example enabled all four larger authentic benchmark proofs to check; defaults rejected them conservatively. Bounds check bytes before decoding, scanner checks JSON nesting before parsing, formula/term cost preflight bounds the supported syntactic expansion, and existing direct checker bounds expanded syntax, depths and memo count. Invalid/input limit rejection is fail closed; exit 1 for malformed/rejected packet or proof/guard, exit 2 for malformed task/config, digest mismatch or IO/usage. A failure can reflect an insufficient resource budget, not an invalid proof. These guards are not a formal peak memory or time theorem; direct verification still traverses materialized formula syntax and can be expensive. Native runtime/OS resource errors cannot certify success.

## Measured actual verification

Seven real V3 Peanlib proof/independent task pairs were encoded with the direct
relative-special PC4 format, checked by the built runtime, compressed with the
bounded PNC Brotli transport, and checked again using the external packet digest.
All seven raw/packed acceptance reports matched. Three used default guards;
four required raising syntax and context syntax bounds to 32,000,000.

| Measurement | Seven-sample aggregate |
| --- | ---: |
| Original high-level V3 proof JSON | 12,251,410 B |
| Direct PC4 + PNC/Brotli9 incl. all headers | 555,468 B |
| Aggregate reduction vs high-level JSON | 95.47% |

Measured native raw-check wall time 0.63–3.57 seconds; packed 1.33–4.21 seconds,
including process startup, task read and transport where applicable. Maximum
observed direct native subprocess peak RSS was 517,196 KiB. The earlier
Brotli11 encoder experiment measured 95.93% for the raw compressed PC4 payload,
not the currently implemented Brotli9 PNC command. This is not a speedup claim
or a uniform ratio on all proof families; comparisons against V3 primitive
Replay tables are smaller. No formal native resource bound or encoder-completeness
theorem is claimed.

## Verification assurance

The stock suite checks the named direct parser/checker acceptance theorems and
compatibility with the original PA calculus for zero axiom dependencies, and
runs closed positive/negative, sharing, rule and target tests. The CLI and
transport boundaries additionally have actual runtime regression tests. The
old standalone replay commands remain separate and continue to require
independent stock Lean verification when a standalone receipt is needed.

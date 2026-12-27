# Peanis direct DAG integration candidate (unreleased; no version bump)

Base: exact official Peanis V3 `0635186e36a48abecdb8b6631ecef31db10b353a` plus independently stock-tested compressed storage transport and direct primitive DAG modules. The new module import names and CLI, tests, docs, and encoder integration still require a fresh official stock build and all release tests. The previously verified direct checker and pure relative wire parser remain the logical core; this integration draft is not a completed release or independently certified standalone proof receipt.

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

## Release gates still required

- Official V3 pin and Lean 4.33.1; `lake build` with all existing `Audit`, `Tests`, `peanis` targets, new `Tests/DAG` modules and new `Peanis/DAG/CLI` imports.
- Audit `acceptCompressed_correct`, `acceptInferred_correct`, `verifyInferredStats`, `acceptBytes_correct`, `acceptRelativeBytes_correct`, compatibility lemmas and saved closed typed/PI4 tests: no axioms. Prior exact unchanged semantics compiled in isolated modules; renamed imports must be checked fresh.
- `node scripts/direct-dag-test.mjs` actual stock-built CLI end-to-end positive/negative, deterministic encoder, task pinning, limits, transport and old behavior. Run every pre-existing stock/standalone/MCP/interface test and compressed transport regression including actual receipt comparisons. No version bump until those pass.
- Re-run the seven authentic direct packets with their independent actual `task.json` files using the built executable, default and configured larger caps. Preserve raw inputs, output/packet hashes, timings, and exact acceptance; do not transform wrong-goal or insufficient-budget cases into successful credit.

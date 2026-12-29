# Supported stock Lean toolchains

Peanis supports the following exact official releases:

| Lean | Compiler commit | Role |
|---|---|---|
| 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` | Repository default and historical receipt pin |
| 4.37.1 | `6be762c4573d467cf3159beda61a8e74cc269a36` | Additional supported stock compiler |

The top-level `lean-toolchain` remains unchanged. There are still no external Lean package dependencies in the core. The separate Foundation-based first-order Con(PA) companion retains its own pin.

Use a dedicated fresh checkout or worktree per compiler; **never share compiled .lake artifacts between versions**. Install both releases with Elan, then select one in the environment for building, testing and running tools. For example on Unix:

```sh
elan toolchain install leanprover/lean4:v4.33.1
elan toolchain install leanprover/lean4:v4.37.1
# In a fresh checkout dedicated to 4.37.1:
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
lean --version
lake +leanprover/lean4:v4.37.1 build
node scripts/test-compatibility.mjs
node scripts/test.mjs
```

PowerShell:

```powershell
$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.37.1'
lean --version
lake build
node scripts/test-compatibility.mjs
node scripts/test.mjs
```

Repeat in a separate checkout with `leanprover/lean4:v4.33.1` (including the explicit `lake +leanprover/lean4:v4.33.1 build` invocation). The GitHub Actions matrix in `stock-lean.yml` runs separate uncached jobs with both exact toolchains. The focused gate validates the exact official compiler commit, full stock core build and audit, CLI contract, legacy/checked/direct/hybrid receipt routes, independent standalone replay, direct DAG and compressed proof positive/negative tests, and MCP. The existing full release suite also accepts either exact pin.

Launch MCP with the selected checkout as its working directory and `ELAN_TOOLCHAIN` set. The executable's `version` response reports the actual compiler it was built with. The static `reference` JSON continues to describe the historical default and is intentionally unchanged. Stock replay subprocesses select the same official Elan toolchain as the executable, so linked .olean files are not silently checked with a different release. If using a directly installed stock toolchain rather than Elan, keep that exact toolchain on PATH for both build and replay.

No certificate schema, primitive language, wire format, task binding, proof export source header, or existing receipt hash is migrated. Historical standalone replay source retains its original header and can be independently replayed on either supported compiler. In particular, direct DAG runtime checks remain distinct from the independent stock Lean receipt.

## Compatibility detail

Lean 4.37.1's generic UInt8 Boolean equality is provided through an order package whose transitive host dependencies include propext, Classical.choice and Quot.sound. The two strict binary decoders now compare header bytes by explicit UInt8.toNat and primitive Nat Boolean equality; the zero-axiom byte-matching semantics theorem is included in the strict DAG audit. A missing byte still rejects, and all accepted/rejected wire semantics and exact receipt paths are unchanged. The previous zero-axiom root requirements are preserved, not relaxed.

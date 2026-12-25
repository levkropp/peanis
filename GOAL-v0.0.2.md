# Peanis v0.0.2 release-candidate checks

This candidate changes no Peanis PA/ACA0 rules, syntax, or kernel.
Build Audit, Tests and peanis with official stock Lean 4.33.1. Run MCP
tests and checked-regression.py on small, representative medium and
large task-pinned proof inputs. Require original legacy output and
standalone receipts to remain unchanged, and the opt-in checked
receipt to retain exactly the original six audited theorem types.
Ensure the linked stock first pass and the independent standalone use
identical proof bodies. Verify fallback, task mismatch, hole and malformed
rejection. Preserve exact old v0.0.1 checkout and historical Peanlib
receipt provenance; do not rewrite evidence during a version update.
The release candidate does not enable slean or an independently compiled
native PA checker as a trust anchor. These remain separate research.

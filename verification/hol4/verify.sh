#!/usr/bin/env bash
# Source-only, no downloaded artifacts and no changes to production Peanis.
set -euo pipefail
# The generated proof syntax contains Unicode, including on Windows hosts.
export PYTHONUTF8=1
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
mode=${1:-model}
case "$mode" in model|lean|application|all) ;; *) echo 'usage: verify.sh [model|lean|application|all]' >&2; exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 "$here/spec/gen_wire.py"
python3 "$here/spec/gen_rules.py"
if [ -f "$here/SHA256SUMS" ]; then (cd "$here" && sha256sum -c SHA256SUMS >/dev/null); fi
pin() {
  local root=$1 expected=$2
  [ "$(git -C "$root" rev-parse HEAD)" = "$expected" ] || { echo "wrong source pin: $root (expected $expected)" >&2; exit 2; }
  [ -z "$(git -C "$root" status --porcelain --untracked-files=no)" ] || { echo "modified tracked source: $root" >&2; exit 2; }
}
if [ "$mode" = model ] || [ "$mode" = application ] || [ "$mode" = all ]; then
  : "${HOL4_ROOT:?Set HOL4_ROOT to the pinned built standard HOL4 source checkout}"
  HOL4_ROOT=$(cd "$HOL4_ROOT" && pwd); export HOL4_ROOT
  pin "$HOL4_ROOT" b92a6db59ff2b41870fb3481adec0323bdb8803f
  export PATH="$HOL4_ROOT/bin:$PATH"
  [ -x "$HOL4_ROOT/bin/Holmake" ] && [ -x "$HOL4_ROOT/bin/hol" ]
fi
audit() {
  local script=$1 marker=$2
  shift 2
  "$HOL4_ROOT/bin/hol" "$@" < "$script" > audit.log 2>&1
  cat audit.log
  # HOL's interactive REPL need not return a nonzero OS exit on a SML exception;
  # the audit scripts print the marker only in the same successful checked block.
  grep -Fq "$marker" audit.log
}
build_model() {
  mkdir -p "$work/model"
  cp "$here/model/"*Script.sml "$here/model/AuditAll.sml" "$here/model/EncoderFixtureAudit.sml" "$work/model/"
  (cd "$work/model"
   Holmake -j1 peanisSharedRulesTheory.uo
   audit AuditAll.sml 'PASS actual HOL4 model and shared-rule equivalence audit'
   export PEANIS_WIRE_FIXTURES="$here/fixtures/encoder"
   audit EncoderFixtureAudit.sml 'PASS exact emitted reflexivity HOL authority, certificate parser, and acceptance')
}
build_lean() {
  local prefix
  prefix=$(cd "$repo" && lake env lean --print-prefix)
  local lean="$prefix/bin/lean"
  "$lean" --version | grep -F 'version 4.33.1'
  [ -f "$repo/.lake/build/lib/lean/Peanis.olean" ] ||
    { echo 'First build stock Lean Peanis at the repository root with lake build.' >&2; exit 2; }
  mkdir -p "$work/lean"
  cp "$here/lean/"{SharedPA,WireConstructors,SharedWire,PortReference,CheckWire,Encoder,EmitWire}.lean "$work/lean/"
  (cd "$work/lean"
   export LEAN_PATH="$work/lean:$repo/.lake/build/lib/lean"
   for f in SharedPA WireConstructors SharedWire PortReference CheckWire; do
     "$lean" -o "$f.olean" "$f.lean"
   done
   local auth="$here/fixtures/zero-eq.authority"
   local out
   out=$("$lean" --run CheckWire.lean "$auth" "$here/fixtures/zero-eq.proof")
   [ "$out" = 'ACCEPT-PA-REFERENCE-1' ]
   for name in one-eq.proof hole.proof; do
     if out=$("$lean" --run CheckWire.lean "$auth" "$here/fixtures/$name"); then
       echo "unexpected acceptance: $name" >&2; exit 1
     else [ "$?" = 1 ] && [ "$out" = 'REJECT-PA-REFERENCE-1' ]; fi
   done
   "$lean" -o Encoder.olean Encoder.lean > encoder-audit.log
   cat encoder-audit.log
   grep -Fq "'HOLPA.Wire.encode_exact' depends on axioms: [propext, Quot.sound]" encoder-audit.log
   grep -Fq "'HOLPA.Wire.combinedBytes_exact' depends on axioms: [propext, Quot.sound]" encoder-audit.log
   "$lean" -o EmitWire.olean EmitWire.lean
   for name in reflexivity zero_add; do
     "$lean" --run EmitWire.lean "$here/fixtures/encoder/$name.task.json" "$repo/Examples/$name.json" "$work/lean/$name"
     for ext in authority proof expanded.json; do
       cmp "$work/lean/$name.$ext" "$here/fixtures/encoder/$name.$ext"
     done
   done
   if "$lean" --run EmitWire.lean "$here/fixtures/encoder/reflexivity.task.json" "$repo/Examples/zero_add.json" "$work/lean/mismatch"; then
     echo "unexpected mismatching export" >&2; exit 1
   else [ "$?" = 1 ]; fi
   [ ! -e "$work/lean/mismatch.authority" ] && [ ! -e "$work/lean/mismatch.proof" ]
   echo 'PASS independent stock Lean canonical wire diagnostics')
}
build_application() {
  : "${CAKEMLDIR:?Set CAKEMLDIR to the pinned built official CakeML source checkout}"
  CAKEMLDIR=$(cd "$CAKEMLDIR" && pwd); export CAKEMLDIR
  pin "$CAKEMLDIR" fdca1b784d46507b099f2641e32f013a042aacc4
  [ -f "$CAKEMLDIR/misc/cakeml-heap" ] ||
    { echo 'Build the official pinned CakeML misc/cakeml-heap first.' >&2; exit 2; }
  mkdir -p "$work/application"
  cp "$here/application/"*Script.sml "$here/application/Holmakefile" "$here/application/TextIOAuditStrict.sml" "$work/application/"
  (cd "$work/application"
   Holmake -j1 peanisApplicationEquivTheory.uo
   audit TextIOAuditStrict.sml 'PASS actual application TextIO source proof audit' "--holstate=$CAKEMLDIR/misc/cakeml-heap")
}
case "$mode" in
 model) build_model;;
 lean) build_lean;;
 application) build_model; build_application;;
 all) build_lean; build_model; build_application;;
esac

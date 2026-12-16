#!/usr/bin/env bash
# Independent check: optional and slow, not part of verify.sh; for a third party who does not want to trust our proof
# files or our build. It re-checks the claims with the checkers that ship with the toolchain pinned in
# lean/lean-toolchain, and catches anything a tactic or metaprogram might have added without the kernel:
# `lake comparator` (lean/safety/comparator/): every claim of lean/safety/SpecProofGlue.lean proves the statement
# the challenge states from the spec alone (lean/safety/comparator/Challenge.lean), with the standard axioms only,
# checked by Lean's kernel and by the external kernels `leanchecker-paranoid`, `nanoda`, `con-leche` and `con-ron`
# over an export of the claims and all they use. Not `lean4lean` (the fifth kernel `--paranoid` would add):
# it fails here on `RV.Blake.pr3` with a deterministic timeout (`lean4lean exited with 1`) where the other four
# accept, so the external kernels are named in the configuration instead of `--paranoid`. On Linux the project is
# built and exported in a `bwrap` sandbox; on macOS there is none, and the run is unsandboxed (said in the output).
# About 9 min, up to 15 GB of memory (Apple M3 Max, built tree).
# Not covered: declarations no claim uses (unused lemmas, spec definitions no claim mentions) are not in the export,
# so they are checked only by the normal build's kernel, not re-checked by a second one.
# `verify.sh` takes about 15 min: run this by hand every few months at most, never per commit or as part of another
# check.
#   ./independent-verify.sh
set -euo pipefail
cd "$(dirname "$0")/lean"

echo "== build (the checkers read the compiled .olean files)"
lake build 2>&1 | grep -E "error|Build completed"

echo "== 1. lake comparator: the claims (safety/comparator/), Lean's kernel + leanchecker-paranoid, nanoda, con-leche,"
echo "   con-ron (not lean4lean: see the header)"
BIN="$(dirname "$(lake env which lean)")"
CFG=.lake/comparator-backup.json
KERNELS='"Lean paranoid": ["leanchecker-paranoid", "--silent", "--from-export"], "nanoda": ["nanoda_bin"], '
KERNELS+='"con-leche": ["con-leche"], "con-ron": ["con-ron"]'
awk -v k="$KERNELS" '/"permitted_axioms"/ { print "  \"external_kernels\": {" k "}," } { print }' \
  safety/comparator/comparator.json > "$CFG"
SANDBOX=()
if [[ "$(uname)" == Darwin ]]; then
  echo "WARNING: macOS has no bwrap sandbox: lake comparator runs UNSANDBOXED (--inadvisably-no-sandbox)"
  SANDBOX=(--inadvisably-no-sandbox)
fi
PATH="$BIN:$PATH" lake comparator --config "$CFG" "${SANDBOX[@]+"${SANDBOX[@]}"}" \
  || { echo "FAIL: lake comparator rejected the claims (above)"; exit 1; }
echo "OK: lake comparator accepted every claim ($(grep -c '^theorem' safety/comparator/Challenge.lean) claims)"

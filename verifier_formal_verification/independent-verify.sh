#!/usr/bin/env bash
# Independent check: optional and slow, not part of verify.sh; for a third party who does not want to trust our proof
# files or our build. It re-checks the claims with the checkers that ship with the toolchain pinned in
# lean/lean-toolchain, and catches anything a tactic or metaprogram might have added without the kernel:
# `lake comparator`: every claim of the spec, stated from the spec alone (lean/generated/comparator/Challenge.lean), is
# proven by its theorem of proof/ (Solution.lean there), with the standard axioms only, checked by Lean's kernel and by
# the external kernels `leanchecker-paranoid`, `nanoda`, `con-leche` and `con-ron` over an export of the claims and all
# they use. The list of claims comes from a run that loads the spec only (lean/safety/gen/comparator.sh). Not
# `lean4lean` (the fifth kernel `--paranoid` would add): it fails here on `RV.Blake.pr3` with a deterministic timeout
# (`lean4lean exited with 1`) where the other four accept, so the external kernels are named in the configuration
# instead of `--paranoid`. On Linux the project is built and exported in a `bwrap` sandbox; on macOS there is none,
# and the run is unsandboxed (said in the output).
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

echo "== lake comparator's files, generated into generated/comparator/ (not committed): safety/gen/comparator.sh"
safety/gen/comparator.sh

echo "== 1. lake comparator: the claims (generated/comparator/), Lean's kernel + leanchecker-paranoid, nanoda,"
echo "   con-leche, con-ron (not lean4lean: see the header)"
BIN="$(dirname "$(lake env which lean)")"
CFG=.lake/comparator-backup.json
KERNELS='"Lean paranoid": ["leanchecker-paranoid", "--silent", "--from-export"], "nanoda": ["nanoda_bin"], '
KERNELS+='"con-leche": ["con-leche"], "con-ron": ["con-ron"]'
awk -v k="$KERNELS" '/"permitted_axioms"/ { print "  \"external_kernels\": {" k "}," } { print }' \
  generated/comparator/comparator.json > "$CFG"
SANDBOX=()
if [[ "$(uname)" == Darwin ]]; then
  echo "WARNING: macOS has no bwrap sandbox: lake comparator runs UNSANDBOXED (--inadvisably-no-sandbox)"
  SANDBOX=(--inadvisably-no-sandbox)
fi
PATH="$BIN:$PATH" lake comparator --config "$CFG" "${SANDBOX[@]+"${SANDBOX[@]}"}" \
  || { echo "FAIL: lake comparator rejected the claims (above)"; exit 1; }
echo "OK: lake comparator accepted every claim ($(grep -c '^theorem' generated/comparator/Challenge.lean) claims)"

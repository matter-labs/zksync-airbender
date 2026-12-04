#!/usr/bin/env bash
# One-command check: rebuild the binary, check the Lean copy of it, check every proof, check the final theorem's
# statement and axioms. Everything generated must be identical to what is committed.
#   ./verify.sh            # everything that proves the final theorems
#   ./verify.sh --sanity   # also run both images and the delegations on the RV32 spec for a few inputs (a test, ~3 min;
#                          # proofs cover all of it: the final theorems state that their assumptions can be met)
set -euo pipefail
cd "$(dirname "$0")"

echo "== 0. lean-sail (pinned, fetched on demand; not committed)"
sail/fetch-lean-sail.sh

echo "== 1. Rust build (deterministic, both variants) + Lean images"
(cd rust && ./build.sh >/dev/null 2>&1)
git diff --exit-code -- build/app.sha256 build/app_mop.sha256 lean/image/Image.lean lean/image/ImageMop.lean \
  || { echo "FAIL: a binary or Image*.lean differs from the committed one"; exit 1; }
cat build/app.sha256 build/app_mop.sha256

echo "== 2. Generated decode lemmas / code lists"
lean/gen/words.sh
git add -N lean/slop/Slop/RV/Code
git diff --exit-code -- lean/slop/Slop/RV/Code || { echo "FAIL: generated code files are stale"; exit 1; }
(cd lean && python3 gen/machine_checks.py)
git diff --exit-code -- lean/slop/Slop/Equiv/Checks.lean || { echo "FAIL: Slop/Equiv/Checks.lean is stale (gen/machine_checks.py)"; exit 1; }

echo "== 3. Lean build: spec, proofs, the Sail equivalence and the tests in one lake build (per-module CPU recorded)"
[[ -d lean/sail-rv32/SailRV32 ]] || { echo "FAIL: no generated Sail model (run sail/regen.sh)"; exit 1; }
(cd lean && python3 scripts/module_budget.py build Human HumanSail Slop Slop.RV.FinalPlain Slop.RV.FinalMop Slop.Deleg \
  Slop.Equiv.Decode Slop.Equiv.Final Slop.Sail.InterpreterMachine Image Test dump_image run_image) || { echo "FAIL: lake build"; exit 1; }
echo "== 3b. Module budget: every module compiles in at most 30 s of CPU, alone (lean/scripts/module_budget.py)"
(cd lean && python3 scripts/module_budget.py check) || { echo "FAIL: module budget"; exit 1; }
echo "== 3c. No warnings: Lean and Lake report none for any module of ours (lean/scripts/no_warnings.py); dependencies"
echo "   and the generated Sail model are not ours"
(cd lean && python3 scripts/no_warnings.py .lake/verify-build-Human.log) || { echo "FAIL: warnings in our code"; exit 1; }

echo "== 4. Final theorems (our spec, delegation runs, test vectors, our spec vs Sail): each proves its human/ statement,"
echo "   standard axioms only (lean/check/Audit.lean)"
out=$(cd lean && lake env lean check/Audit.lean 2>&1) || { echo "$out"; echo "FAIL: audit"; exit 1; }
echo "$out"
# Lean wraps long axiom lists over several lines: join before matching
lists=$(tr '\n' ' ' <<<"$out" | grep -oE "depends on axioms: \[[^]]*\]" | tr -s ' ' || true)
bad=$(grep -vE "^depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" \
  <<<"$lists" || true)
[[ -z "$bad" ]] || { echo "$bad"; echo "FAIL: non-standard axioms"; exit 1; }
n=$(( $(grep -c . <<<"$lists" || true) + $(grep -c "does not depend on any axioms" <<<"$out" || true) ))
want=$(grep -c '^#print axioms' lean/check/Audit.lean)
[[ $n -eq $want ]] || { echo "FAIL: $n axiom reports for $want #print axioms"; exit 1; }
echo "$n final theorems, standard axioms only"

echo "== 5. Trust checks (lean/human/Human/Trust.lean): statements only from human/ and the trusted libraries,"
echo "   human/ imports nothing else, no axiom/sorry/native evaluation, unsafe code only in the listed tactic modules"
(cd lean && python3 scripts/check_trusted_code.py) || { echo "FAIL: trusted code"; exit 1; }
out=$(cd lean && lake env lean check/TrustCheck.lean 2>&1) || { echo "$out"; echo "FAIL: trust checks"; exit 1; }
echo "$out"
grep -q "trust check: OK" <<<"$out" || { echo "FAIL: trust checks"; exit 1; }

if [[ "${1:-}" == "--sanity" ]]; then
  echo "== 6. Sanity (not a proof): run both images and the delegations on the RV32 spec for a few inputs"
  (cd lean && .lake/build/bin/run_image)
fi
echo "OK: the images at build/app.bin, build/app_mop.bin satisfy RV.ProgramCorrect, RV.ProgramCorrectMop (lean/human/Human/Theorems.lean)"
echo "OK: and Airbender.ProgramCorrect, Airbender.ProgramCorrectMop on the Sail-based Airbender machine (lean/human/HumanSail/Theorems.lean)"

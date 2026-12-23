#!/usr/bin/env bash
# The fast everyday check, for development: rebuild the binaries, check the Lean copies of them and every generated
# file, build everything (spec, proofs, the audit's challenge and solution, and the fast rules of lean/dev/: every
# claim proven with the standard axioms, the spec/proof split enforced), run the tests (lean/test/, known answers from
# Airbender's Rust), check the module budget.
# Everything generated must be identical to what is committed.
#   ./dev-build.sh
# Not the audit: that is audit-verify.sh (`lake comparator`, slow), which this script predicts. Step 1 backs
# an input that the audit takes as given: the committed binaries are what the Rust source builds to.
# Needs: elan (Lean), rustup (cargo), python3, git; and, only to generate the Sail model when it is missing (a fresh
# clone): z3, opam, cmake and jq. A fresh clone takes long once (Sail compiler, Sail model, the Mathlib modules we import, every
# proof); after that only what changed is redone. The time of each step is printed at the end.
# The Sail model is generated once and kept: after a change of step 1 of audit-verify.sh or of the Sail config, delete
# lean/generated/SailRV32 (the audit generates it again on every run).
set -euo pipefail
cd "$(dirname "$0")"
TIMES=""; LAP=$SECONDS
lap() { TIMES+="$(printf '%6d s  %s' $((SECONDS - LAP)) "$1")"$'\n'; LAP=$SECONDS; }  # the time since the last lap
trap 'echo "== time per step (total $SECONDS s)"; printf "%s" "$TIMES"' EXIT  # also when a step fails

echo "== 0. Sail model (generated when missing; not committed)"
if [[ ! -d lean/generated/SailRV32 ]]; then
  echo "   no Sail model: step 1 of audit-verify.sh (about 7 min; first installs the pinned Sail compiler: 12 min)"
  # the audit's own commands, so that this check and the audit build the same model
  (cd lean && sed -n '/^# 1\. /,/^# 2\. /p' ../audit-verify.sh | bash -euo pipefail)
  [[ -d lean/generated/SailRV32 ]] || { echo "FAIL: step 1 of audit-verify.sh wrote no Sail model"; exit 1; }
fi
lap "0. Sail model: generate (nothing when present)"

echo "== 0b. The dependencies' Lean, each timed apart from ours: the Mathlib modules we import, the Sail model"
mkdir -p lean/.lake
# compiled from source the first time (or run `lake exe cache get` in lean/ before, for Mathlib's prebuilt files)
MATHLIB=$(grep -rhoE '^(public |private )?(meta )?import (all )?Mathlib[A-Za-z0-9_.]*' lean/spec lean/proof \
  lean/test lean/comparator lean/dev | awk '{ print "+" $NF }' | sort -u)
(cd lean && lake build $MATHLIB > .lake/dev-build-mathlib.log 2>&1) \
  || { tail -30 lean/.lake/dev-build-mathlib.log; echo "FAIL: lake build of the Mathlib modules we import"; exit 1; }
lap "0b. lake build: the Mathlib modules we import (first run: fetches the packages too)"
(cd lean && lake build @SailRV32/SailRV32 > .lake/dev-build-sail.log 2>&1) \
  || { tail -30 lean/.lake/dev-build-sail.log; echo "FAIL: lake build of the Sail model"; exit 1; }
lap "0b. lake build: the Sail model"

echo "== 1. Rust build (deterministic, both variants) + Lean images"
(cd demo && ./build.sh >/dev/null 2>&1)
git diff --exit-code -- demo/build/app.sha256 demo/build/app_mop.sha256 lean/generated/verifier-binaries/Image.lean \
  lean/generated/verifier-binaries/ImageMop.lean \
  || { echo "FAIL: a binary or Image*.lean differs from the committed one (known: the order of some functions depends"
       echo "      on the absolute path of this checkout, see README.md)"; exit 1; }
cat demo/build/app.sha256 demo/build/app_mop.sha256
lap "1. Rust build of the two binaries, Lean images"

echo "== 2. Generated files: decode lemmas / code lists, machine checks, expected outputs"
lean/proof/gen/words.sh
git add -N lean/proof/Proof/RV/Code
git diff --exit-code -- lean/proof/Proof/RV/Code || { echo "FAIL: generated code files are stale"; exit 1; }
(cd lean && python3 proof/gen/machine_checks.py)
git diff --exit-code -- lean/proof/Proof/Equiv/Checks.lean \
  || { echo "FAIL: Proof/Equiv/Checks.lean is stale (proof/gen/machine_checks.py)"; exit 1; }
lap "2. generated files"
# the expected outputs of test/Test/Machine/Checks.lean, from Airbender's VM and crates (under 1 s once tools/kat is
# built)
(cd tools/kat && cargo run -q -- expected) | cmp -s - lean/generated/expected-outputs/ExpectedOutputs.lean \
  || { echo "FAIL: lean/generated/expected-outputs/ExpectedOutputs.lean is stale (tools/kat, -- expected)"; exit 1; }
lap "2. expected outputs (first run: builds tools/kat)"

echo "== 3. lake build: spec, proofs, lean/comparator/ (the audit's challenge and solution) and"
echo "   lean/dev/LakeRules/ (the fast rules, among them every claim proven with the standard axioms only); no sorry,"
echo "   no warning (lakefile.toml); per-module CPU recorded"
(cd lean && python3 dev/module_budget.py build) || { echo "FAIL: lake build"; exit 1; }
# Lake's own warnings about our files (a non-module importing Mathlib, ...) are not Lean's: no option makes them errors
# without also failing on the dependencies' warnings
if grep -E "^warning: (spec/|proof/|comparator/|dev/|generated/verifier-binaries/)" \
    lean/.lake/dev-build-default.log; then
  echo "FAIL: Lake warns about our files"; exit 1; fi
# the rules' reports, one line each (absent when Lake restored a rule's module from its artifact cache)
grep -oE "LakeRules: [A-Za-z]+: OK.*" lean/.lake/dev-build-default.log || true
lap "3. lake build: our Lean (spec, proofs, comparator, dev)"

echo "== 3b. lake test: the known answers from Airbender's Rust (lean/test/), each proven with the standard axioms only"
(cd lean && python3 dev/module_budget.py test) || { echo "FAIL: lake test"; exit 1; }
if grep -E "^warning: (test/|generated/expected-outputs/)" lean/.lake/dev-build-test.log; then
  echo "FAIL: Lake warns about our test files"; exit 1; fi
grep -oE "Test: OK.*" lean/.lake/dev-build-test.log || true
lap "3b. lake test"

echo "== 3c. Module budget: every module compiles in at most 30 s of CPU, alone (lean/dev/module_budget.py)"
(cd lean && python3 dev/module_budget.py check) || { echo "FAIL: module budget"; exit 1; }
lap "3c. module budget"

echo "== 4. Text checks for what leaves nothing in the environment"
# no match in the Lean sources under the given paths (grep: 0 found, 1 none, 2 error)
no_match() { local rc=0; grep -rnE --include='*.lean' "$@" || rc=$?; [[ $rc -eq 1 ]]; }
OURS="lean/spec lean/proof lean/test lean/comparator lean/dev lean/generated/verifier-binaries"
OURS+=" lean/generated/expected-outputs"
# Declarations added without the kernel: the complete check for this class is audit-verify.sh's `lake comparator`
no_match 'skipKernelTC|addDeclWithoutChecking' $OURS \
  || { echo "FAIL: a Lean source of ours adds declarations without the kernel"; exit 1; }
# `sorry` with its warning off and native evaluation, which an `example` leaves out of the environment
# (lean/dev/LakeRules/NoAxiomsOrUnsafeCode.lean sees the rest; the build fails on a `sorry` with its warning on)
no_match '\bwarn\.sorry\b|\b(native_decide|bv_decide)\b|\+native|native := true' $OURS \
  || { echo "FAIL: a Lean source of ours turns off the sorry warning or evaluates natively"; exit 1; }
# lakefile.toml turns the sorry warning off for lake comparator's challenge only (lean/comparator/Challenge.lean,
# which states each claim with `sorry` for its proof)
[[ "$(awk '/^name = / { lib = $3 } /warn\.sorry/ { print lib }' lean/lakefile.toml)" == '"Challenge"' ]] \
  || { echo "FAIL: lean/lakefile.toml turns off the sorry warning for a library other than Challenge"; exit 1; }
# Lean files that no rule imports (executables, generators, the unused-code report, the tests and their data): the
# environment checks do not see them
no_match '\b(axiom|sorry|unsafe|partial|implemented_by|extern)\b' lean/comparator/DumpImage.lean \
    lean/proof/gen lean/dev/budget_unused.lean lean/test lean/generated/expected-outputs \
  || { echo "FAIL: an executable, generator, report or test of ours declares an axiom or holds sorry or unsafe code"
       exit 1; }
# spec/ (lean/dev/LakeRules/NoAxiomsOrUnsafeCode.lean checks its declarations): no `sorry` or native evaluation in an
# `example`, and no command, macro or elaborator (what they add is not in the source text)
SPEC_TEXT='\b(sorry|native_decide|syntax|macro|macro_rules|elab|elab_rules|command_elab|declare_syntax_cat|addDecl'
SPEC_TEXT+='|addAndCompile|compileDecl|elabCommand|modifyEnv|setEnv|run_cmd|run_elab|run_meta|builtin_initialize)\b'
SPEC_TEXT+='|\+native|native := true|#eval|^\s*initialize\b'
no_match "$SPEC_TEXT" lean/spec \
  || { echo "FAIL: spec/ uses sorry, native evaluation or elaboration-time code"; exit 1; }
lap "4. text checks"

echo "OK: the images at demo/build/app.bin, demo/build/app_mop.bin satisfy RV.ProgramCorrect, RV.ProgramCorrectMop (lean/spec/Machine/Theorems.lean)"
echo "OK: and Airbender.ProgramCorrect, Airbender.ProgramCorrectMop on the Sail-based Airbender machine (lean/spec/Machine/SailAgreement/Theorems.lean)"

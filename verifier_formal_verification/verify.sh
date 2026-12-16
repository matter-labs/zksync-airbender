#!/usr/bin/env bash
# One-command check: rebuild the binaries, check the Lean copies of them and every generated file, build everything
# (spec, proofs, expected outputs, and lean/safety/: every claim proven with the standard axioms, the spec/proof split
# enforced), check the module budget. Everything generated must be identical to what is committed.
#   ./verify.sh            # everything that proves the final theorems and the known answers
# The occasional second opinion (other kernels, `lake comparator`) is independent-verify.sh, by hand.
set -euo pipefail
cd "$(dirname "$0")"

echo "== 0. lean-sail (pinned, fetched on demand; not committed)"
tools/sail/fetch-lean-sail.sh

echo "== 1. Rust build (deterministic, both variants) + Lean images"
(cd demo && ./build.sh >/dev/null 2>&1)
git diff --exit-code -- demo/build/app.sha256 demo/build/app_mop.sha256 lean/generated/verifier-binaries/Image.lean \
  lean/generated/verifier-binaries/ImageMop.lean \
  || { echo "FAIL: a binary or Image*.lean differs from the committed one"; exit 1; }
cat demo/build/app.sha256 demo/build/app_mop.sha256

echo "== 2. Generated files: decode lemmas / code lists, machine checks, lake comparator's challenge, expected outputs"
lean/proof/gen/words.sh
git add -N lean/proof/Proof/RV/Code
git diff --exit-code -- lean/proof/Proof/RV/Code || { echo "FAIL: generated code files are stale"; exit 1; }
(cd lean && python3 proof/gen/machine_checks.py)
git diff --exit-code -- lean/proof/Proof/Equiv/Checks.lean \
  || { echo "FAIL: Proof/Equiv/Checks.lean is stale (proof/gen/machine_checks.py)"; exit 1; }
lean/safety/comparator/gen.sh
git add -N lean/safety/comparator
git diff --exit-code -- lean/safety/comparator \
  || { echo "FAIL: lean/safety/comparator/ is stale (lean/safety/comparator/gen.sh)"; exit 1; }
# the expected outputs of spec/Machine/Checks.lean, from Airbender's VM and crates (under 1 s once tools/kat is built)
(cd tools/kat && cargo run --offline -q -- expected) | cmp -s - lean/generated/expected-outputs/ExpectedOutputs.lean \
  || { echo "FAIL: lean/generated/expected-outputs/ExpectedOutputs.lean is stale (tools/kat, -- expected)"; exit 1; }

echo "== 3. lake build: spec, proofs, expected outputs, and lean/safety/ (SpecProofGlue: every claim proven, standard"
echo "   axioms only; SpecProofSplit: the spec/proof split's rules); no sorry, no warning (lakefile.toml); per-module CPU"
echo "   recorded"
[[ -d lean/generated/sail-rv32/SailRV32 ]] \
  || { echo "FAIL: no generated Sail model (run tools/sail/regen.sh)"; exit 1; }
(cd lean && python3 module_budget.py build) || { echo "FAIL: lake build"; exit 1; }
# Lake's own warnings about our files (a non-module importing Mathlib, ...) are not Lean's: no option makes them errors
# without also failing on the dependencies' warnings
if grep -E "^warning: (spec|proof|safety|generated/(verifier-binaries|expected-outputs))/" lean/.lake/verify-build-default.log; then
  echo "FAIL: Lake warns about our files"; exit 1; fi
# the rules' report (absent when Lake restored the module from its artifact cache)
grep -oE "spec/proof split: OK.*" lean/.lake/verify-build-default.log | tail -1 || true

echo "== 3b. Module budget: every module compiles in at most 30 s of CPU, alone (lean/module_budget.py)"
(cd lean && python3 module_budget.py check) || { echo "FAIL: module budget"; exit 1; }

echo "== 4. Text checks for what leaves nothing in the environment"
# no match in the Lean sources under the given paths (grep: 0 found, 1 none, 2 error)
no_match() { local rc=0; grep -rnE --include='*.lean' "$@" || rc=$?; [[ $rc -eq 1 ]]; }
OURS="lean/spec lean/proof lean/safety lean/generated/verifier-binaries lean/generated/expected-outputs"
# Declarations added without the kernel: the complete check for this class is independent-verify.sh's `lake comparator`
no_match 'skipKernelTC|addDeclWithoutChecking' $OURS \
  || { echo "FAIL: a Lean source of ours adds declarations without the kernel"; exit 1; }
# `sorry` with its warning off and native evaluation, which an `example` leaves out of the environment (R-axioms sees
# the rest; the build fails on a `sorry` with its warning on); the comparator's challenge is all `sorry`s by design
no_match '\bwarn\.sorry\b|\b(native_decide|bv_decide)\b|\+native|native := true' --exclude=Challenge.lean $OURS \
  || { echo "FAIL: a Lean source of ours turns off the sorry warning or evaluates natively"; exit 1; }
# Lean programs that no library imports (executables, generators): the environment checks do not see them
no_match '\b(axiom|sorry|unsafe|partial|implemented_by|extern)\b' lean/generated/verifier-binaries/DumpImage.lean \
    lean/proof/gen \
  || { echo "FAIL: an executable or generator of ours declares an axiom or holds sorry or unsafe code"; exit 1; }
# spec/ (lean/safety/SpecProofSplit.lean, R-axioms, checks its declarations): no `sorry` or native evaluation in an
# `example`, and no command, macro or elaborator (what they add is not in the source text)
SPEC_TEXT='\b(sorry|native_decide|syntax|macro|macro_rules|elab|elab_rules|command_elab|declare_syntax_cat|addDecl'
SPEC_TEXT+='|addAndCompile|compileDecl|elabCommand|modifyEnv|setEnv|run_cmd|run_elab|run_meta|builtin_initialize)\b'
SPEC_TEXT+='|\+native|native := true|#eval|^\s*initialize\b'
no_match "$SPEC_TEXT" lean/spec \
  || { echo "FAIL: spec/ uses sorry, native evaluation or elaboration-time code"; exit 1; }

echo "OK: the images at demo/build/app.bin, demo/build/app_mop.bin satisfy RV.ProgramCorrect, RV.ProgramCorrectMop (lean/spec/Machine/Theorems.lean)"
echo "OK: and Airbender.ProgramCorrect, Airbender.ProgramCorrectMop on the Sail-based Airbender machine (lean/spec/Machine/SailAgreement/Theorems.lean)"

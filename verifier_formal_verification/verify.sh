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

echo "== 4. Final theorems (plain-Rust image, field-opcode image), delegation runs, one-hot Blake2s round, standards' test vectors: statements and axioms"
thms=("program_correct : RV.ProgramCorrect" "program_correct_mop : RV.ProgramCorrectMop"
  "blake_compress_run : RV.BlakeCompressRun" "blake_hash_run : RV.BlakeHashRun" "blake_g_run : RV.BlakeGRun"
  "blake_compress_run10 : RV.BlakeCompressRun10" "blake_hash_run10 : RV.BlakeHashRun10" "blake_g_run10 : RV.BlakeGRun10"
  "keccak_special5_run : RV.KeccakSpecial5Run" "keccak_f1600_run : RV.KeccakF1600Run" "calls_run : RV.CallsRun"
  "Delegation.blake_round_one_hot : RV.Delegation.BlakeRoundOneHotClaim" "standard_vectors : RV.StandardVectors")
out=$(cd lean && { printf 'import Slop.RV.FinalPlain\nimport Slop.RV.FinalMop\nimport Slop.Deleg\n'
  for t in "${thms[@]}"; do printf '#check (RV.%s : %s)\n#print axioms RV.%s\n' "${t%% *}" "${t##* }" "${t%% *}"; done
  } | lake env lean --stdin)
echo "$out"
for t in "${thms[@]}"; do
  echo "$out" | grep -q "^RV.$t$" || { echo "FAIL: statement $t"; exit 1; }
  # only the standard axioms (any of them)
  axs=$(echo "$out" | sed -n "s/^'RV.${t%% *}' depends on axioms: \[\(.*\)\]$/\1/p")
  echo "$out" | grep -q "^'RV.${t%% *}' does not depend on any axioms$" \
    || { [[ -n "$axs" ]] && ! tr ',' '\n' <<< "$axs" | tr -d ' ' | grep -qvxE 'propext|Classical\.choice|Quot\.sound'; } \
    || { echo "FAIL: unexpected axioms (${t%% *})"; exit 1; }
done
echo "== 5. Our spec vs Sail"
out=$(cd lean && lake env lean --stdin <<'LEAN'
import Slop.Equiv.Decode
import Slop.Equiv.Final
import Slop.Sail.InterpreterMachine
#check Slop.Interpreter.run_sail_simulation  -- its declared statement (an ascription would unfold `∀ {α}`)
#print axioms Slop.Interpreter.run_sail_simulation
#check (Slop.Interpreter.machine_run_is_sequential : Airbender.MachineRunIsSequentialClaim)
#print axioms Slop.Interpreter.machine_run_is_sequential
#check (Slop.Equiv.decode_is_sail : Airbender.DecodeIsSail)
#print axioms Slop.Equiv.decode_is_sail
#check (Slop.Equiv.step_is_airbender : Airbender.StepIsAirbender)
#print axioms Slop.Equiv.step_is_airbender
#check (Slop.Equiv.program_correct_airbender : Airbender.ProgramCorrect)
#print axioms Slop.Equiv.program_correct_airbender
#check (Slop.Equiv.program_correct_airbender_mop : Airbender.ProgramCorrectMop)
#print axioms Slop.Equiv.program_correct_airbender_mop
LEAN
)
echo "$out"
echo "$out" | grep -q "^Slop.Equiv.decode_is_sail : Airbender.DecodeIsSail$" || { echo "FAIL: DecodeIsSail"; exit 1; }
echo "$out" | grep -q "decode_is_sail' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" \
  || { echo "FAIL: unexpected axioms (DecodeIsSail)"; exit 1; }
echo "$out" | grep -q "^Slop.Equiv.step_is_airbender : Airbender.StepIsAirbender$" \
  || { echo "FAIL: StepIsAirbender"; exit 1; }
echo "$out" | grep -q "step_is_airbender' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" \
  || { echo "FAIL: unexpected axioms (StepIsAirbender)"; exit 1; }
echo "$out" | grep -q "^Slop.Equiv.program_correct_airbender : Airbender.ProgramCorrect$" \
  || { echo "FAIL: Airbender.ProgramCorrect"; exit 1; }
echo "$out" | grep -q "program_correct_airbender' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" \
  || { echo "FAIL: unexpected axioms (Airbender.ProgramCorrect)"; exit 1; }
echo "$out" | grep -q "^Slop.Equiv.program_correct_airbender_mop : Airbender.ProgramCorrectMop$" \
  || { echo "FAIL: Airbender.ProgramCorrectMop"; exit 1; }
echo "$out" | grep -q "program_correct_airbender_mop' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" \
  || { echo "FAIL: unexpected axioms (Airbender.ProgramCorrectMop)"; exit 1; }
for t in "run_sail_simulation : Airbender.RunSailSimulationClaim" \
    "machine_run_is_sequential : Airbender.MachineRunIsSequentialClaim"; do
  echo "$out" | grep -q "^Slop.Interpreter.$t$" || { echo "FAIL: statement $t"; exit 1; }
  echo "$out" | grep -q "^'Slop.Interpreter.${t%% *}' depends on axioms: \[propext, Classical.choice, Quot.sound\]$" \
    || { echo "FAIL: unexpected axioms (${t%% *})"; exit 1; }
done
echo "== 5b. Trust checks (lean/human/Human/Trust.lean): statements only from human/ and the trusted libraries,"
echo "   human/ imports nothing else, no axiom/sorry/native evaluation, unsafe code only in the listed tactic modules"
(cd lean && lake env lean check/TrustCheck.lean 2>&1) | tee /dev/stderr | grep -q "trust check: OK" \
  || { echo "FAIL: trust checks"; exit 1; }


if [[ "${1:-}" == "--sanity" ]]; then
  echo "== 6. Sanity (not a proof): run both images and the delegations on the RV32 spec for a few inputs"
  (cd lean && .lake/build/bin/run_image)
fi
echo "OK: the images at build/app.bin, build/app_mop.bin satisfy RV.ProgramCorrect, RV.ProgramCorrectMop (lean/human/Human/Theorems.lean)"
echo "OK: and Airbender.ProgramCorrect, Airbender.ProgramCorrectMop on the Sail-based Airbender machine (lean/human/HumanSail/Theorems.lean)"

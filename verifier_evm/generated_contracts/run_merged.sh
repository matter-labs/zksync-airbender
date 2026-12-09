#!/bin/sh
# Build the generated verifiers and run their proof controls on Osaka and Amsterdam.
# Run both Rust producers first. Requires Foundry 1.9.0, solc 0.8.38, jq and sha256sum.
# After both suites pass it rewrites each merged/verifier.json (publish_verifier.sh).
# Tests deploy the setup and TestRegistry locally and give the verifier their
# addresses and the manifest's program values. Production registries must approve
# callers and check auxInput.
set -eu
SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ "$#" -ne 0 ]; then
  echo "usage: run_merged.sh" >&2
  exit 1
fi

check_config() {
  FOUNDRY_HARDFORK=$1 forge config --json | jq -e --arg fork "$1" '
    (.hardfork | ascii_downcase) == $fork and .evm_version == "osaka" and .via_ir and .optimizer
    and .optimizer_runs == 1 and .solc == "0.8.38" and .code_size_limit == null
    and .cbor_metadata == false and .bytecode_hash == "none"
  ' >/dev/null
}

artifact_hashes() {
  objects=$(for p do
    jq -cer '[.bytecode.object, .deployedBytecode.object, .deployedBytecode.immutableReferences]' "$p/out/GkrWhirVerifier.sol/GkrWhirVerifier.json" || exit 1
  done) || return 1
  printf '%s\n' "$objects" | sha256sum
}

for mode in pessimistic_conjecture ethproofs_soundcalc; do
  (
    cd "$SCRIPT_DIR/$mode"
    rounds=$(jq -er '.whir_rounds | select(type == "number" and . > 0 and . == floor)' \
      "../../debug_data/$mode/single_tx_calldata_fields.json")
    set -- merged negative/shifted_frontier_read negative/external_pow negative/batching_pow \
      negative/chain_milestones negative/compression_proofs negative/recursion_layers \
      negative/recursion_layers_at_bound
    r=0
    while [ "$r" -lt "$rounds" ]; do
      set -- "$@" "negative/query_pow_$r" "negative/folding_pow_$r"
      if [ "$((r + 1))" -lt "$rounds" ]; then
        set -- "$@" "negative/ood_pow_$r"
      fi
      r=$((r + 1))
    done
    for p do
      ( cd "$p" && check_config osaka && FOUNDRY_HARDFORK=osaka forge build --skip-lint )
    done
    expected=$(artifact_hashes "$@")
    for fork in osaka amsterdam; do
      echo "== $mode ($fork) =="
      (
        cd merged
        check_config "$fork"
        if ! result=$(FOUNDRY_HARDFORK=$fork forge test -vv); then
          printf '%s\n' "$result" >&2
          exit 1
        fi
        printf '%s\n' "$result"
        printf '%s\n' "$result" | grep -Eq '^Suite result: ok\. [1-9][0-9]* passed; 0 failed'
      )
      test "$(artifact_hashes "$@")" = "$expected"
    done
    sh "$SCRIPT_DIR/publish_verifier.sh" merged
    printf '%s artifact hash (creation, runtime template, immutable references): %s\n' "$mode" "${expected%% *}"
  )
done

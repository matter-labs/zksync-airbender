#!/bin/sh
# Write <merged-dir>/verifier.json from the verifier build in <merged-dir>/out.
# Consumers such as era-contracts deploy this bytecode instead of compiling the source.
# run_merged.sh calls this after both fork suites pass, and CI fails if the committed
# file changes. Requires Foundry (forge, cast), jq and sha256sum.
set -eu
if [ "$#" -ne 1 ]; then
  echo "usage: publish_verifier.sh <merged-dir>" >&2
  exit 1
fi
cd "$1"
forge config --json | jq -e '
  .solc == "0.8.38" and .evm_version == "osaka" and .via_ir and .optimizer and .optimizer_runs == 1
  and .cbor_metadata == false and .bytecode_hash == "none"
' >/dev/null
artifact=out/GkrWhirVerifier.sol/GkrWhirVerifier.json
creation=$(jq -er '.bytecode.object | select(startswith("0x") and length > 2)' "$artifact")
runtime=$(jq -er '.deployedBytecode.object | select(startswith("0x") and length > 2)' "$artifact")
creation_keccak=$(cast keccak "$creation")
runtime_keccak=$(cast keccak "$runtime")
source_sha=$(sha256sum src/GkrWhirVerifier.sol | cut -d ' ' -f 1)
setup_sha=$(sha256sum setup.json | cut -d ' ' -f 1)
jq -e \
  --arg source_sha "$source_sha" --arg setup_sha "$setup_sha" \
  --arg creation_keccak "$creation_keccak" --arg runtime_keccak "$runtime_keccak" '
  {
    contract: "GkrWhirVerifier",
    source: { path: "src/GkrWhirVerifier.sol", sha256: $source_sha },
    setup: { path: "setup.json", sha256: $setup_sha },
    compiler: {
      solc_version: "0.8.38", evm_version: "osaka", via_ir: true, optimizer: true,
      optimizer_runs: 1, cbor_metadata: false, bytecode_hash: "none"
    },
    constructor_inputs: [.abi[] | select(.type == "constructor") | .inputs[] | { name, type }],
    creation_code: .bytecode.object,
    creation_code_keccak256: $creation_keccak,
    runtime_code_immutables_zeroed: .deployedBytecode.object,
    runtime_code_immutables_zeroed_keccak256: $runtime_keccak,
    immutable_references: [
      .deployedBytecode.immutableReferences | to_entries[] | (.key | tonumber) as $id
      | .value[] | { ast_id: $id, start, length }
    ] | sort_by(.start)
  }
' "$artifact" >verifier.json.tmp
mv verifier.json.tmp verifier.json

#!/bin/sh
# Build and deploy the L1 verifier and setup through CreateX with Foundry 1.9.0,
# solc 0.8.38 and jq. Supply the soundness mode, RPC and signer, or use the local
# defaults. An external REGISTRY_ADDR must match the generated address and have
# code. The production registry must approve verifier callers and check auxInput.
set -eu
cd "$(dirname "$0")"

case "${1:-}" in
  pessimistic_conjecture|ethproofs_soundcalc) MODE=$1 ;;
  *) echo "usage: $0 <pessimistic_conjecture|ethproofs_soundcalc>" >&2; exit 1 ;;
esac
test "$#" -eq 1

RPC=${RPC:-http://127.0.0.1:8545}
KEY=${KEY:-0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80}
REGISTRY_ADDR=${REGISTRY_ADDR:-}
CREATEX=0xba5ed099633d3b313e4d5f7bdc1305d3c28ba5ed
REGISTRY_SALT=0x00000000000000000000000000000000000000000000000000616972621b0001
VERIFIER_SALT=0x00000000000000000000000000000000000000000000000000616972621b0002
SETUP_SALT=0x00000000000000000000000000000000000000000000000000616972621b0003

fail() {
  printf '%s\n' "$*" >&2
  exit 1
}

code_at() {
  cast code "$1" --rpc-url "$RPC"
}

predict() {
  guarded=$(cast keccak "$1") || return 1
  init_hash=$(cast keccak "$2") || return 1
  digest=$(cast keccak "0xff${CREATEX#0x}${guarded#0x}${init_hash#0x}") || return 1
  printf '0x%s\n' "$(printf '%s' "$digest" | tail -c 40)"
}

hex_bytes() {
  printf '%s\n' "$(( (${#1} - 2) / 2 ))"
}

check_sizes() {
  runtime_bytes=$(hex_bytes "$2")
  init_bytes=$(hex_bytes "$3")
  if [ "$runtime_bytes" -le 0 ] || [ "$runtime_bytes" -gt 24576 ] ||
     [ "$init_bytes" -le 0 ] || [ "$init_bytes" -gt 49152 ]; then
    fail "$1 exceeds Osaka code size limits (runtime $runtime_bytes, initcode $init_bytes)"
  fi
}

check_occupied() {
  occupied=$(code_at "$1")
  if [ "$occupied" != 0x ] && [ "$occupied" != "$2" ]; then
    fail "$3 at $1 has unexpected runtime bytes"
  fi
}

deploy_or_reuse() (
  label=$1 address=$2 salt=$3 init=$4 runtime=$5
  check_occupied "$address" "$runtime" "$label"
  if [ "$occupied" = "$runtime" ]; then
    printf 'Reused %s at %s\n' "$label" "$address"
    exit 0
  fi

  if receipt=$(cast send "$CREATEX" 'deployCreate2(bytes32,bytes)' "$salt" "$init" \
      --value 0 --private-key "$KEY" --rpc-url "$RPC" --json) &&
      printf '%s' "$receipt" | jq -e '.status == "0x1" or .status == "1" or .status == 1' >/dev/null; then
    event_address=$(printf '%s' "$receipt" | jq -er --arg factory "$CREATEX" --arg sig "$creation_sig" '
      [.logs[] | select((.address | ascii_downcase) == $factory and .topics[0] == $sig) | .topics[1]]
      | if length == 1 then "0x" + (.[0][-40:] | ascii_downcase) else error("expected one ContractCreation event") end
    ') || fail "Could not read the $label creation event"
    [ "$event_address" = "$address" ] || fail "$label creation event returned $event_address, expected $address"
    [ "$(code_at "$address")" = "$runtime" ] || fail "$label at $address has unexpected runtime bytes"
    tx=$(printf '%s' "$receipt" | jq -er '.transactionHash')
    printf 'Deployed %s at %s (%s)\n' "$label" "$address" "$tx"
  else
    [ "$(code_at "$address")" = "$runtime" ] || fail "Creation failed for $label at $address"
    printf 'Reused %s at %s after concurrent creation\n' "$label" "$address"
  fi
)

cd "$MODE/merged"
forge build src/GkrWhirVerifier.sol src/TestRegistry.sol --offline --skip-lint

source=src/GkrWhirVerifier.sol
manifest=setup.json
registry_artifact=out/TestRegistry.sol/TestRegistry.json
verifier_artifact=out/GkrWhirVerifier.sol/GkrWhirVerifier.json
generated_registry=$(sed -n 's/.*constant __TEMPLATE_REGISTRY = address(0x00\([0-9a-f]\{40\}\));.*/0x\1/p' "$source")
[ -n "$generated_registry" ] || fail "Missing generated registry constant"
[ "$(code_at "$CREATEX")" != 0x ] || fail "Missing CreateX factory code at $CREATEX"
jq -e --arg factory "$CREATEX" --arg salt "$SETUP_SALT" --arg registry "$generated_registry" '
  .factory == $factory and .salt == $salt and .registry == $registry
  and (.contract | type == "object")
' "$manifest" >/dev/null || fail "Setup manifest factory, salt, registry or contract does not match"

if [ -z "$REGISTRY_ADDR" ]; then
  registry_init=$(jq -er '.bytecode.object' "$registry_artifact")
  registry_runtime=$(jq -er '.deployedBytecode.object' "$registry_artifact")
  registry=$(predict "$REGISTRY_SALT" "$registry_init")
  check_sizes TestRegistry "$registry_runtime" "$registry_init"
  check_occupied "$registry" "$registry_runtime" TestRegistry
else
  registry=$(printf '%s' "$REGISTRY_ADDR" | tr 'A-F' 'a-f')
fi
[ "$registry" = "$generated_registry" ] ||
  fail "Selected registry $registry differs from generated registry $generated_registry"
if [ -n "$REGISTRY_ADDR" ]; then
  [ "$(code_at "$registry")" != 0x ] || fail "External registry $registry has no code"
fi

verifier_init=$(jq -er '.bytecode.object' "$verifier_artifact")
verifier_runtime=$(jq -er '.deployedBytecode.object' "$verifier_artifact")
verifier=$(predict "$VERIFIER_SALT" "$verifier_init")
check_sizes GkrWhirVerifier "$verifier_runtime" "$verifier_init"
check_occupied "$verifier" "$verifier_runtime" GkrWhirVerifier

entry=$(jq -ec '.contract' "$manifest")
setup_init=$(printf '%s' "$entry" | jq -er '.initcode | select(test("^0x([0-9a-f]{2})+$"))')
setup_address=$(printf '%s' "$entry" | jq -er '.address')
setup_runtime=0x$(printf '%s' "$setup_init" | cut -c 27-)
check_sizes Setup "$setup_runtime" "$setup_init"
length=$(hex_bytes "$setup_runtime")
length_hex=$(printf '%04x' "$length")
[ "$setup_init" = "0x61${length_hex}600c5f3961${length_hex}5ff3${setup_runtime#0x}" ] ||
  fail "Setup has unexpected initcode prefix"
case "$setup_runtime" in 0x00*) ;; *) fail "Setup does not start with STOP" ;; esac
runtime_hash=$(cast keccak "$setup_runtime")
init_hash=$(cast keccak "$setup_init")
[ "$setup_address" = "$(predict "$SETUP_SALT" "$setup_init")" ] || fail "Setup has unexpected CREATE2 address"
printf '%s' "$entry" | jq -e --argjson length "$length" --arg runtime "$runtime_hash" --arg init "$init_hash" '
  .runtime_bytes == $length and .runtime_hash == $runtime and .initcode_hash == $init
' >/dev/null || fail "Setup has unexpected manifest size or hashes"
grep -Fxq "    uint256 constant SETUP_ADDRESS = 0x00${setup_address#0x};" "$source" &&
  grep -Fxq "    uint256 constant SETUP_HASH = $runtime_hash;" "$source" ||
  fail "Setup differs from the generated verifier literals"
check_occupied "$setup_address" "$setup_runtime" Setup

creation_sig=$(cast sig-event 'ContractCreation(address indexed newContract, bytes32 indexed salt)')
if [ -z "$REGISTRY_ADDR" ]; then
  deploy_or_reuse TestRegistry "$registry" "$REGISTRY_SALT" "$registry_init" "$registry_runtime"
fi
printf 'Registry %s\n' "$registry"
deploy_or_reuse Setup "$setup_address" "$SETUP_SALT" "$setup_init" "$setup_runtime"
printf 'Setup %s\n' "$setup_address"
deploy_or_reuse GkrWhirVerifier "$verifier" "$VERIFIER_SALT" "$verifier_init" "$verifier_runtime"
printf 'GkrWhirVerifier %s\n' "$verifier"

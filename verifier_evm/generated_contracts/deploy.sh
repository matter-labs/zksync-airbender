#!/bin/sh
# Requires Foundry v1.9.0 on PATH and a Glamsterdam-capable chain.
# Deterministic deployment of the L1 wrap GkrWhirVerifier through the CreateX factory
# (https://github.com/pcaversaccio/createx, pre-deployed on most networks at the fixed address
# below) via `ICreateX.deployCreate2(bytes32 salt, bytes initCode)`, so its address is a pure
# function of (factory, salt, initCode).
#
# The verifier takes NO constructor arguments and writes no state. On success it returns
# `abi.encode(publicInput, auxInput)`; the caller must compare `auxInput` (the recursion chain
# hash) with the expected chain of the program it accepts.
#
# CREATE2 reverts on an address collision; change the salt to deploy again.
# Feed the printed verifier address to ./send_proof.sh afterwards.
set -e
cd "$(dirname "$0")"

case "${1:-}" in
  pessimistic_conjecture|ethproofs_soundcalc) MODE=$1; shift ;;
  *) echo "usage: $0 <pessimistic_conjecture|ethproofs_soundcalc>" >&2; exit 1 ;;
esac

# ---- configuration: edit for the target network ------------------------------------------------
RPC=${RPC:-http://127.0.0.1:8545}
KEY=${KEY:-0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80}
# First 20 bytes zero + 21st byte zero = CreateX's unpermissioned, non-redeploy-protected salt
# flavor (anyone can reproduce the address).
VERIFIER_SALT=0x00000000000000000000000000000000000000000000000000616972621b0002
# ------------------------------------------------------------------------------------------------

CREATEX=0xba5Ed099633D3B313e4D5F7bdc1305d3c28ba5Ed

# deploy_create2 <salt> <initcode> -> prints the created address (from the factory's event)
deploy_create2() {
  receipt=$(cast send "$CREATEX" "deployCreate2(bytes32,bytes)" "$1" "$2" \
    --private-key "$KEY" --rpc-url "$RPC" --json)
  status=$(printf '%s' "$receipt" | jq -r '.status')
  if [ "$status" != "0x1" ] && [ "$status" != "1" ]; then
    echo "ERROR: deployCreate2 transaction failed (status $status)" >&2
    exit 1
  fi
  creation_sig=$(cast sig-event "ContractCreation(address indexed newContract, bytes32 indexed salt)")
  topic=$(printf '%s' "$receipt" | jq -r --arg sig "$creation_sig" \
    '.logs[] | select(.topics[0] == $sig) | .topics[1]' | head -1)
  if [ -z "$topic" ] || [ "$topic" = "null" ]; then
    echo "ERROR: no ContractCreation event in the deployment receipt" >&2
    exit 1
  fi
  cast parse-bytes32-address "$topic"
}

echo "== building GkrWhirVerifier =="
( cd "$MODE/merged" && forge build >/dev/null )

factory_code=$(cast code "$CREATEX" --rpc-url "$RPC")
if [ "$factory_code" = "0x" ]; then
  echo "ERROR: no CreateX factory code at $CREATEX on this RPC." >&2
  echo "       Use a network where CreateX is deployed (or etch/deploy it first)." >&2
  exit 1
fi

echo "== deploying GkrWhirVerifier() via CreateX deployCreate2 =="
initcode=$(jq -r '.bytecode.object' "$MODE/merged/out/GkrWhirVerifier.sol/GkrWhirVerifier.json")
ADDR=$(deploy_create2 "$VERIFIER_SALT" "$initcode")
echo "   GkrWhirVerifier : $ADDR"
# The runtime has no getter: compare its bytes with the generated runtime prefix
# plus embedded setup.
prefix=$(jq -r '.deployedBytecode.object' "$MODE/merged/out/GkrWhirVerifier.sol/GkrWhirVerifierCode.json")
setup=$(sed -n 's/.*bytes.concat(.*hex"\([0-9a-f]*\)").*/\1/p' "$MODE/merged/src/GkrWhirVerifier.sol")
deployed=$(cast code "$ADDR" --rpc-url "$RPC")
if [ -z "$setup" ] || [ "$deployed" != "0x${prefix#0x}${setup}" ]; then
  echo "ERROR: deployed verifier runtime differs from the generated code and setup" >&2
  exit 1
fi
echo "== done =="
echo "send the proof transaction with:"
echo "   ./send_proof.sh $MODE $ADDR"

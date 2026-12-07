#!/bin/sh
# Submit one raw proof call to a deployed GkrWhirVerifier with Foundry v1.9.0.
# Use the verifier address printed by deploy.sh for the selected registry and setup.
# Use FOUNDRY_HARDFORK=amsterdam for simulation against an Amsterdam RPC.
set -e
cd "$(dirname "$0")"

case "${1:-}" in
  pessimistic_conjecture|ethproofs_soundcalc) MODE=$1; shift ;;
  *) echo "usage: $0 <pessimistic_conjecture|ethproofs_soundcalc> <verifier-address> (or set VERIFIER_ADDR)" >&2; exit 1 ;;
esac

# Defaults target a local development node; override for the deployment's RPC and signer.
RPC=${RPC:-http://127.0.0.1:8545}
KEY=${KEY:-0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80}

VERIFIER_ADDR=${1:-${VERIFIER_ADDR:-}}
if [ "$#" -gt 1 ] || [ -z "$VERIFIER_ADDR" ]; then
  echo "usage: $0 <mode> <verifier-address> (or set VERIFIER_ADDR)" >&2
  exit 1
fi

# The proof's hex exceeds Linux's per-argument limit. Forge reads it from disk and
# signs/broadcasts the call without passing the proof through argv or the environment.
export VERIFIER_ADDR
cd "$MODE/merged"
forge script --offline script/SendProof.s.sol:SendProof --broadcast --private-key "$KEY" --rpc-url "$RPC"

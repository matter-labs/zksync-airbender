# L1 wrap EVM verifiers

The wrap verifier checks the GKR and WHIR parts of the L1 wrap proof in one
transaction. The canonical proof and operation mode come from the `.l1` bundle
of `fixtures/chains/<mode>/l1.json.zlib`, where `<mode>` is
`pessimistic_conjecture` or `ethproofs_soundcalc`. Packing and the WHIR schedule
come from the wrap's ProverConfig. The expected PC comes from the guest binary
and must match the bundle.

Each mode's `merged/` directory contains the verifier source, the
`src/IVerificationRegistry.sol` interface it imports, `setup.json`, the
compiled verifier in `verifier.json` and the Foundry project. The verifier source uses the circuit, prover config and setup
frontier level, with the inits/teardowns top bits set by the circuit geometry and
the wrap guest's 16 MiB address space. The manifest records the frontier level,
the program's final PC and the setup data contract's initcode, initcode hash,
runtime length and runtime hash.

Both modes use a level-9 frontier. The setup data contract holds STOP, 512
physical frontier nodes, the setup cap image and the GKR term table in that
order. The hash covers all those bytes. Compare it with the generator's output
for the intended program. The constructor takes the registry and setup
addresses, runtime hash and final PC. The verifier checks the setup
hash at construction and before copying setup bytes on each call.
`MEMORY_LAYOUT.md` gives the exact ranges and copy destinations.
[Setup commitment audit procedure](../ARCHITECTURE.md#setup-commitments)

The generator derives lookup PoW from the prover config's security level and
base soundness, the circuit, and the Keccak transcript sampler. The generator
takes the maximum of the lookup PoW and the wrap's 20-bit external floor. The
lookup requirement is 8 bits for the pessimistic wrap and 14 bits for the
Ethproofs wrap, so both verifiers check one shared 20-bit PoW. Configured PoW
difficulties must fit the 64-bit calldata nonce width. The generator requires
one byte-sized top-bits value per teardown set, in strictly increasing order.

The pessimistic wrap uses folds `[1,4,4,4,5]`, query PoW `[27,25,30,30,30]`,
folding PoW `[10,10,9,10,10]`, and 14 bits of batching PoW. Each intermediate
oracle uses one OOD sample with PoW `[18,20,26,30]`. The final polynomial has
64 coefficients. The oracle domain logs are `[32,32,31,32,32]` and the cap
size is 8. The Ethproofs wrap has a 2^22 trace and a cap size of 16. Its four
internal rounds leave 64 final coefficients. The soundcalc driver reads the
generated ProverConfig and computes the certificate.

## Generate and test

From the repository root, with Foundry v1.9.0 and solc 0.8.38 installed:

```sh
cargo test -p verifier_evm --release --test generate_contracts -- --ignored
cargo test -p verifier_evm --release --test flatten_calldata -- --ignored
sh verifier_evm/generated_contracts/run_merged.sh
```

The runner compiles with the Osaka target, via IR, optimizer runs 1 and no CBOR
metadata. It
runs both proof suites on Osaka and Amsterdam using the same bytecode. The
tests deploy the setup contract with CREATE, check its bytes and the
verifier's runtime with its immutable references zeroed, and enforce Osaka size
limits for every creation. The controls cover invalid constructor arguments,
missing and altered setup code, and a successful proof with setup deployed at
another address through CREATE. The committed proof also fails with a changed
final PC or a constructor hash that matches altered frontier, cap or table
bytes. Negative verifier sources change one line to shift the
frontier read or raise a PoW difficulty derived by replaying the committed
proof. The suites also check decoder and WHIR mutations, the 64-byte return,
and registry behavior.

CI runs the Rust tests, producers and both fork suites, then checks the
generated files for drift. [Proof and setup frontier generation](../../fixtures/README.md)

## Published verifier bytecode

After both fork suites pass, `run_merged.sh` calls `publish_verifier.sh` to
write `merged/verifier.json` from the build it tested. The CI drift check
covers this file. Consumers that pin bytecode instead of compiling the
source, such as era-contracts, deploy from it:

- `creation_code` is the verifier initcode without constructor arguments.
  Deploy `creation_code` followed by
  `abi.encode(registry, setup, setupHash, finalPc)`, with the types in
  `constructor_inputs`. `setup` is the setup data contract deployed from
  `setup.json`'s `contract.initcode`. `setupHash` is its `contract.runtime_hash`
  and `finalPc` is `final_pc`.
- `runtime_code_immutables_zeroed` is the deployed runtime with its four
  32-byte immutables set to zero. `immutable_references` gives each
  immutable's name and offset. To check a deployment, zero those ranges in its
  code and compare the keccak256 with
  `runtime_code_immutables_zeroed_keccak256`.
- `creation_code_keccak256` is the keccak256 of `creation_code`.
- `source`, `interface` and `setup` give each file's path relative to
  `merged/` and its sha256.
- `compiler` gives the build settings.

To reproduce the bytecode, compile `src/GkrWhirVerifier.sol` with solc 0.8.38
using these settings: EVM version `osaka`, `viaIR` on, the optimizer on with
1 run, `appendCBOR` false and `bytecodeHash` `none`. Plain solc
`--standard-json` output matches the Forge build byte for byte. Without
metadata, the bytecode depends only on the source text and these settings.
The source pins `pragma solidity =0.8.38;`, the compiler the suites test. Via
IR is required: the legacy pipeline fails with stack-too-deep.

The verifier calls `markVerified` on its registry. That interface is in its own
file, `src/IVerificationRegistry.sol`, with the pragma `>=0.8.20 <0.9.0`.
Registries should vendor this file unchanged, check it against
`interface.sha256`, and implement it explicitly
(`contract Registry is IVerificationRegistry`). The compiler then checks the
`markVerified(bytes32,bytes32)` signature the verifier calls.

## Deploy on Osaka and verify on either fork

Use a network with CreateX at
`0xba5Ed099633D3B313e4D5F7bdc1305d3c28ba5Ed`. Set `RPC` and `KEY` for the
network and signer. Both scripts default to a local development node.
Run these commands from this directory:

```sh
./deploy.sh <mode>
./send_proof.sh <mode> <verifier-address>
```

`deploy.sh` uses CreateX to deploy the default TestRegistry, setup data contract
and verifier, with one zero-value transaction per missing account. The script
recomputes the setup hashes and CREATE2 address and checks occupied accounts
and Osaka size limits before broadcasting. It appends the ABI-encoded
`(registry, setup, setupHash, finalPc)` arguments to the verifier creation
bytecode. All four affect the predicted CREATE2 address. The script
checks the address in each creation event and checks registry and setup runtime
hashes. It reuses a verifier when code exists at the predicted address.

Use the registry, setup and verifier addresses printed by `deploy.sh` for this
deployment. Set `REGISTRY_ADDR` to use an external registry
with the same generated verifier and manifest.
The external registry must already have code and implement
`IVerificationRegistry`. Before approval, compare the verifier's creation
bytecode with the compiled artifact and decode all four constructor arguments.
Check both addresses against the intended deployments and the setup hash and
final PC against the manifest generated for the intended program. Verify
the setup code hash at the selected address. The registry must authorize
verifier callers and compare `auxInput` with the expected recursion chain hash.
The verifier itself rejects a proof whose chain state (registers x26..x29) is
not one that precedes the wrap in its soundness mode, including its number of
compression proofs, or that has more recursion layers than the generated bound.

`send_proof.sh` reads `single_tx_calldata.hex` from disk and sends one raw
call. The verifier reports and returns the same 64 bytes, the final registers
x10..x17 and x18..x25 as little-endian u32 words. The Osaka deployments
continue to verify at the same addresses on Glamsterdam. Set
`FOUNDRY_HARDFORK=amsterdam` for Forge simulation against an Amsterdam RPC.

## Local receipt measurements

Fresh Anvil 1.9.0 nodes on Osaka and Amsterdam used the mainnet CreateX runtime.
Each proof made the first mark in its registry. Verifier initcode sizes include
the 128 bytes of ABI-encoded constructor arguments.

| Mode | Verifier runtime / initcode (B) | Setup runtime / initcode (B) | Calldata (B) | First proof gas (Osaka) | First proof gas (Amsterdam) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `pessimistic_conjecture` | 20,387 / 20,819 | 16,410 / 16,422 | 64,726 | 3,289,095 | 4,157,464 |
| `ethproofs_soundcalc` | 20,389 / 20,821 | 16,666 / 16,678 | 109,268 | 5,418,107 | 7,008,152 |

| Mode | Setup creation gas (Osaka) | Verifier creation gas (Osaka) | Setup creation gas (Amsterdam) | Verifier creation gas (Amsterdam) |
| --- | ---: | ---: | ---: | ---: |
| `pessimistic_conjecture` | 3,605,430 | 4,457,664 | 25,591,508 | 31,601,378 |
| `ethproofs_soundcalc` | 3,660,295 | 4,458,312 | 25,986,901 | 31,604,692 |

The gas figures were measured on an earlier build, before the verifier checked
the recursion chain state and before the build dropped its 54-byte metadata
tail (an `INVALID` byte and the CBOR metadata). The sizes are the current
build's.

TestRegistry creation used 178,311 gas on Osaka and 1,075,599 gas
on Amsterdam. The Amsterdam proof
receipts matched their calldata floors.

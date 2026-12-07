# L1 wrap EVM verifiers

The wrap verifier checks the GKR and WHIR parts of the L1 wrap proof in one
transaction. The canonical proof and operation mode come from the `.l1` bundle
of `fixtures/chains/<mode>/l1.json.zlib`, where `<mode>` is
`pessimistic_conjecture` or `ethproofs_soundcalc`. Packing and the WHIR schedule
come from the wrap's ProverConfig. The expected PC comes from the guest binary
and must match the bundle.

Each mode's `merged/` directory contains the verifier, `setup.json` and the
Foundry project. The manifest contains the single setup data contract, its
exact initcode and runtime hash, and the factory, raw setup salt and registry
used for generation. Both modes use a level-9 frontier. The setup data
contract holds STOP, 512 physical frontier nodes, the setup cap image and
the GKR term table in that order. The verifier checks the
runtime hash on each call before copying setup bytes. `MEMORY_LAYOUT.md`
gives the exact ranges and copy destinations. The compiler artifact's
`.deployedBytecode.object` gives the complete verifier runtime, including
Solidity metadata. [Setup commitment audit procedure](../ARCHITECTURE.md#setup-commitments)

The generator derives lookup PoW from the prover config's security level and
base soundness, the circuit, and the Keccak transcript sampler. The generator
takes the maximum of the lookup PoW and the wrap's 20-bit external floor. The
lookup requirement is 8 bits for the pessimistic wrap and 14 bits for the
Ethproofs wrap, so both verifiers check one shared 20-bit PoW. Configured PoW
difficulties must fit the 64-bit calldata nonce width. The generator also
requires strictly increasing top bits.

The pessimistic wrap uses folds `[1,4,4,4,5]`, query PoW `[27,25,30,30,30]`,
folding PoW `[10,10,9,10,10]`, and 14 bits of batching PoW. Each intermediate
oracle uses one OOD sample with PoW `[18,20,26,30]`. The final polynomial has
64 coefficients. The oracle domain logs are `[32,32,31,32,32]` and the cap
size is 8. The Ethproofs wrap has a 2^22 trace and a cap size of 16. Its four
internal rounds leave 64 final coefficients. Its ProverConfig supplies the
soundcalc certificate.

## Generate and test

From the repository root, with Foundry v1.9.0 and solc 0.8.38 installed:

```sh
cargo test -p verifier_evm --release --test generate_contracts -- --ignored
cargo test -p verifier_evm --release --test flatten_calldata -- --ignored
sh verifier_evm/generated_contracts/run_merged.sh
```

The runner compiles with the Osaka target, via IR and optimizer runs 1. It
runs both proof suites on Osaka and Amsterdam using the same bytecode. The
tests deploy the setup contract with CREATE2, check its bytes and the
verifier's runtime, and enforce Osaka size limits for every creation. Setup
mutation tests cover missing code, a flipped byte in the frontier, cap image
and table, and a byte insertion after STOP. Each negative verifier uses the same
setup as the positive verifier and changes one line. The controls cover a
different final PC, a one-byte shift in the frontier read, and PoW gates with
raised difficulty derived by replaying the committed proof. The suites also
check decoder and WHIR mutations, the 64-byte return, and registry behavior.

CI runs the Rust tests, producers and both fork suites, then checks the
generated files for drift. [Proof and setup frontier generation](../../fixtures/README.md)

## Deploy on Osaka and verify on either fork

Use a network with CreateX at
`0xba5Ed099633D3B313e4D5F7bdc1305d3c28ba5Ed`. Set `RPC` and `KEY` for the
network and signer. Both scripts default to a local development node.
Run these commands from this directory:

```sh
./deploy.sh <mode>
./send_proof.sh <mode> <verifier-address>
```

`deploy.sh` builds the production artifacts, checks CreateX and the selected
registry against the generated deployment, recomputes the setup hashes and
CREATE2 address, and checks occupied accounts and Osaka size limits before
broadcasting. It deploys the default TestRegistry if needed, then the setup
data contract and the no-argument verifier, one zero-value transaction per
missing account. It checks the creation event and compares the deployed
runtime bytes with the manifest or compiler artifact. Rerunning the command
reuses byte-identical deployments and completes missing creations.

The committed projects pin TestRegistry at
`0x78D549f2A140923c517c23b008DFfE979B3c4E91`. Its independent source keeps
the CREATE2 initcode stable. For an external registry, generate the verifier
and manifest with its address and set `REGISTRY_ADDR` to that address.
The external registry must already have code and implement
`IVerificationRegistry`. It must authorize verifier callers and compare
`auxInput` with the expected recursion chain hash.

`send_proof.sh` reads `single_tx_calldata.hex` from disk and sends one raw
call. The verifier reports and returns the same 64 bytes, the final registers
x10..x17 and x18..x25 as little-endian u32 words. The Osaka deployments
continue to verify at the same addresses on Glamsterdam. Set
`FOUNDRY_HARDFORK=amsterdam` for Forge simulation against an Amsterdam RPC.

## Local receipt measurements

Anvil 1.9.0 used a stand-in CreateX factory with the same CREATE2 salt guard.
Each proof made the first registry mark on its fork. The Amsterdam proof
node loaded the Osaka state saved after deployment.

| Mode | Setup address | Verifier address |
| --- | --- | --- |
| `pessimistic_conjecture` | `0xe3aaeb1ad09aa8dea232a3fc5e64bfc158e5b700` | `0x21ea32b7b2ac856bf41d810fd0376a25f31877e1` |
| `ethproofs_soundcalc` | `0x935e862d8aa57dbf43827366c9219423e155139c` | `0x25f6c29b858059e481e41275cc3d708bdab26fce` |

| Mode | Verifier runtime / initcode (B) | Setup runtime / initcode (B) | Calldata (B) | First proof gas (Osaka) | First proof gas (Amsterdam) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `pessimistic_conjecture` | 20,287 / 20,313 | 16,410 / 16,422 | 64,726 | 3,289,012 | 4,157,464 |
| `ethproofs_soundcalc` | 20,289 / 20,315 | 16,666 / 16,678 | 109,268 | 5,417,993 | 7,008,152 |

| Mode | Setup creation gas (Osaka) | Verifier creation gas (Osaka) | Setup creation gas (Amsterdam) | Verifier creation gas (Amsterdam) |
| --- | ---: | ---: | ---: | ---: |
| `pessimistic_conjecture` | 3,603,918 | 4,447,455 | 25,589,896 | 31,590,569 |
| `ethproofs_soundcalc` | 3,658,782 | 4,448,463 | 25,985,288 | 31,594,243 |

Separate fresh deployments used 176,814 gas for TestRegistry
on Osaka and 1,074,002 gas on Amsterdam. The Amsterdam proof
receipts matched their calldata floors.

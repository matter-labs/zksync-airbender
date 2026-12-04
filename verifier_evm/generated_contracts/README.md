# L1 wrap EVM verifiers

The wrap verifier checks the GKR and WHIR parts of the L1 wrap proof in one
transaction. The canonical proof and operation mode come from
the `.l1` bundle of `fixtures/chains/<mode>/l1.json.zlib`, where `<mode>` is
`pessimistic_conjecture` or `ethproofs_soundcalc`. Packing and the WHIR schedule
come from the wrap's ProverConfig. The expected PC comes from the guest binary
and must match the bundle.

Each mode's `merged/` directory contains its verifier with embedded setup data
and Foundry tests. The contract producer also regenerates the ignored `negative/`
projects for each mode. `wrong_final_pc` pins a different final PC. Each PoW
control raises one difficulty above the committed proof's leading-zero count.
The producer replays the proof transcript to compute these counts, checks the
64-bit calldata nonce bound and asserts that each negative source differs from
the real verifier on one line.
The merged suite deploys all controls and requires rejection of the honest proof.
The `ood_pow_*` projects cover every OOD-PoW gate. The suite also alters
an OOD value.

Generate the verifier, then deploy `GkrWhirVerifier()` with no constructor arguments. The
final PC and setup are compiled into the runtime. After deployment `deploy.sh` compares the
complete runtime with the generated code and setup. The verifier writes no state, so callers
can reach it with STATICCALL (for example from a `view` function).

The generator derives lookup PoW from the security level and the circuit. Wrap
configs must leave the lookup PoW floor unset. The generator takes the maximum
of the lookup PoW and the wrap's external floor. Configured PoW difficulties must
fit the 64-bit calldata nonce width. The generator also requires strictly
increasing top bits.

The pessimistic wrap uses folds `[1,4,4,4,5]`, query PoW `[27,25,30,30,30]`, and folding PoW
`[10,10,9,10,10]` per step. The batching PoW derives to 14 bits. Each intermediate
oracle uses one OOD sample with PoW `[18,20,26,30]`. The final polynomial has
64 coefficients. The oracle domain logs are `[32,32,31,32,32]`, the cap is 8,
and the setup frontier is level 10. The config documents its conditional pessimistic soundness accounting. The
Ethproofs wrap has a 2^22 trace, a cap of 32 and a level-10 setup frontier.
Its ProverConfig is the source for the soundcalc certificate.

The constructor returns exactly `type(GkrWhirVerifierCode).runtimeCode || setup data`:
frontier, cap image and GKR term table. Verification reads setup with
`codecopy`, without an external data contract. Its start is `codesize() - SETUP_DATA_BYTES`;
Solidity's metadata trailer is inside the runtime prefix. Deploy `GkrWhirVerifier`, whose
constructor returns that array, rather than the `GkrWhirVerifierCode` runtime template.

The generated `<mode>/merged/MEMORY_LAYOUT.md` lists all memory regions,
SEED's disjoint absorb scratch and cache, POINT's exact bound, and setup's internal offsets.
The runtime layout is relative to the code tail: setup occupies the last `SETUP_DATA_BYTES`
bytes. `test_create_requires_glamsterdam_size_limit` reports the actual runtime size, and
`test_embedded_setup_matches_reference` checks the byte-exact runtime prefix.

`test_embedded_setup_matches_reference` checks every deployed runtime-prefix byte, the exact
setup length and its pinned Keccak256. It catches a toolchain that appends bytes after the
constructor's returned array. The Rust producer independently pins the setup length and
Keccak256 for both modes.
`test_merged_single_tx` exercises the setup reads. `test_rejects_shifted_setup` appends a
byte after setup using `vm.etch`, checks rejection of the canonical proof, then restores the
code and checks acceptance. `test_rejects_altered_setup_data` covers frontier, cap and term
table mutations.

The verifier targets Glamsterdam's EIP-7954 size limit of 65,536 bytes; its runtime
exceeds the earlier 24,576-byte limit. Use Foundry v1.9.0 and solc 0.8.38. The
projects compile for `osaka` because solc's Amsterdam target is experimental, and
run tests with `hardfork = "amsterdam"` and `code_size_limit = 65536`. Keep the
transaction gas cap disabled: Foundry's CREATE harness does not pass the EIP-8037
state-gas reservoir to CREATE when that cap is enabled. The plain CREATE test
asserts the size dependency and reports the deployed size and CREATE gas delta.

With Foundry v1.9.0, solc 0.8.38 and these settings, the pessimistic verifier has a
49,250-byte runtime and 55,677-byte initcode, and its CREATE test reports 78,955,337 gas.
The Ethproofs verifier has a 50,053-byte runtime and 56,624-byte initcode, and its CREATE
test reports 80,244,595 gas. The canonical 64,451-byte pessimistic proof has a calldata
floor of 4,139,864 gas, which a raw verification transaction pays. These figures describe
Foundry's Amsterdam model.

Send the raw bytes in `single_tx_calldata.hex` to the verifier, without an ABI selector.
On success it returns the 64-byte tuple `(publicInput, auxInput)`: final registers
x10..x17 and x18..x25 (little-endian u32s). x18..x25 hold the recursion chain hash, which
identifies the proven program and every recursion verifier above it; the
verifier does not check it. The caller must compare `auxInput` with the expected chain
hash of the program it accepts.

From the repository root, with Foundry v1.9.0 first on PATH:

```sh
cargo test -p verifier_evm --release --test generate_contracts -- --ignored
cargo test -p verifier_evm --release --test flatten_calldata -- --ignored
sh verifier_evm/generated_contracts/run_merged.sh
```

`deploy.sh <mode>` builds the selected L1 project and deploys the verifier.
`send_proof.sh <mode> <verifier-address>` reads the committed calldata
through `<mode>/merged/script/SendProof.s.sol`
and broadcasts one verification transaction. The proof stays on disk rather than in
a command argument, whose length limit it exceeds on Linux. Both scripts expect a
Glamsterdam-capable RPC; override `RPC` and `KEY` for the node and signer in use.

The EVM CI job runs the Rust tests and these producers, builds and tests both modes,
and rejects any tracked drift or untracked output under verifier_evm. Negative renders
and Foundry outputs are ignored. For proof and setup-frontier regeneration, follow the
[fixture README](../../fixtures/README.md).

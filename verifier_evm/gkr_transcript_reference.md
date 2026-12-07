# L1 wrap encoding invariants

The bundle paths and resolved `ProverConfig` are pinned in
[tests/common/mod.rs](tests/common/mod.rs). Auxiliary data supplies the
`OperationMode::SingleChunk` boundary state and external-challenge floor; packing
comes from the configuration. The generator derives the effective external difficulty
as the maximum of the lookup requirement and the wrap's external floor, using the
same circuit, security level and functions as the prover. Difficulties are bounded by
the 64-bit calldata nonce width, and inits/teardowns top bits must be strictly increasing.

[seed.rs](src/seed.rs) owns transcript initialization and the verified statement.
Initial-preimage words are little-endian u32s; WHIR digest words are big-endian
u32s. Proth120 field absorptions use 16-byte big-endian values, and PoW nonces use
eight big-endian bytes. A PoW step absorbs its nonce even at difficulty zero.

[replay_gkr_points](src/encoding/replay.rs) is an encoding oracle. It checks
transcript order, shape and the WHIR batching claim; it does not verify the full
proof or PoW difficulty. Proof acceptance belongs to the generated Solidity
verifier and [WHIR template](src/templates/whir.sol). The calldata decoder rejects
unconsumed input.

Each WHIR round carries a separately padded 123-bit run of `(c0,c2)` pairs,
followed by one big-endian u64 nonce per folding step when folding PoW is
nonzero. The verifier absorbs the reconstructed polynomial, verifies that
step's nonce, then draws its folding challenge. A zero folding difficulty
uses a plain challenge and carries no folding nonces.

After committing an intermediate cap, the prover grinds an OOD nonce; the
verifier checks it before drawing the OOD point. Both then absorb its raw
big-endian u128 value. The verifier
checks the value is canonical before absorbing it. Query PoW, query indices
and the delinearization challenge follow. The OOD value receives power
`delta`; queries continue at `delta^2`. The generator sizes deferred constraints
and 32-value leaf scratch from the schedule and rejects multiple OOD samples.

The statement passed to `IVerificationRegistry.markVerified` is
`publicInput || auxInput` (64 bytes). The two words concatenate registers
x10..x17 and x18..x25 as little-endian u32s;
[verified_mark](src/seed.rs) computes the same tuple. The registry must accept
only approved verifier addresses (`msg.sender`), each bound to its setup by the data
contract's runtime hash, and compare `auxInput` with the expected recursion chain hash.
There are no public getter selectors: a successful call verifies a proof and reports
the statement. The deployer predicts the default TestRegistry address and checks
its runtime hash, or takes a nonzero external registry address with code. It
predicts the setup address from the manifest initcode and passes both addresses,
the checked setup runtime hash and the manifest final PC to the constructor.

The decoder copies the setup cap image from the setup data contract before
initializing the GKR transcript. The image is eight little-endian u32 words
per digest. Each level-9 setup frontier node uses the 25-byte prefix of the
big-endian word serialization. WHIR reads it from the same contract at
`1 + 25 * cap_index`, using the physical node index. The verifier checks the
data contract runtime hash before either copy. See the [setup commitment audit procedure](ARCHITECTURE.md#setup-commitments).

[encoding_roundtrip.rs](tests/encoding_roundtrip.rs) checks round
factorization, including exceptional challenges. Run Rust checks with
`cargo test -p verifier_evm --tests`; cryptographic acceptance and rejection
controls require [run_merged.sh](generated_contracts/run_merged.sh).
Each negative render changes one line, shifting the frontier read or raising a
PoW difficulty derived from the committed proof. Each must reject the honest
proof. Real pad-bit cases assert their geometry from the calldata field map, and
Merkle controls include the memory+witness path. Folding controls cover every
round, including the final arm. OOD-PoW controls cover every intermediate oracle.

Proof and setup-frontier producer commands are in the
[fixture README](../fixtures/README.md).
The EVM producers read `.l1` from the CLI `l1.json` artifact. The
[contract harness README](generated_contracts/README.md) gives contract
and calldata producer commands. The CI producer-and-diff check validates
committed contracts against current inputs and templates.

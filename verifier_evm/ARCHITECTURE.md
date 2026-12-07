# L1 EVM wrap verifier

The L1 wrap uses Proth120 and Keccak256. `encoding::encode_single_tx` emits the
compressed GKR and WHIR proof streams consumed by the generated fallback. The
generator derives PoW difficulties from the circuit and prover config, including
the wrap's external floor, and pins the final PC, top bits, setup and registry.
The projects are `generated_contracts/pessimistic_conjecture/merged/` and
`generated_contracts/ethproofs_soundcalc/merged/`. Both share the contract,
calldata and control producers and use level-9 setup frontiers. The pessimistic
wrap has a 2^21 trace and a cap of 8. The Ethproofs wrap has a 2^22 trace, a
cap of 16 and four internal WHIR rounds. A successful verifier call reports the
statement to the pinned registry and returns the same 64 bytes. See the
[L1 wrap README](generated_contracts/README.md)
for generation, deployment, file-backed proof submission and rejection controls.

## Setup commitments

The verifier binds the setup through a literal data contract address and runtime
hash. It checks the address with `EXTCODEHASH` on each call before
copying any setup bytes. WHIR authenticates each setup opening to a level-9
frontier node. Of the setup bytes, the GKR transcript absorbs only the setup
cap image. The proof omits the upper siblings, so generation checks that
reducing the whole frontier yields the trusted setup cap.

For independent verification, take the physical node ranges from each mode's
`MEMORY_LAYOUT.md` and decode the setup frontier in order. Pad each 25-byte
digest to 32 bytes on the right, then reduce adjacent pairs with Keccak256,
truncating and right-padding each parent until the cap level. Serialize the
resulting cap as eight little-endian u32 words per digest. Compare it with the
cap image in the setup data contract and the trusted circuit setup cap.
Reproduce the GKR term table from the circuit and compare its packed bytes
with the setup data contract. Check the approved verifier's complete runtime, including
its registry constant and the generated setup hash, against the compiled
artifact and data contract. The registry must authorize the verifier by
`msg.sender` and check `auxInput` against the intended recursion chain.

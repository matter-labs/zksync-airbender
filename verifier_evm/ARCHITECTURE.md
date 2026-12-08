# L1 EVM wrap verifier

The L1 wrap uses Proth120 and Keccak256. `encoding::encode_single_tx` emits the
compressed GKR and WHIR proof streams consumed by the generated fallback. The
generator derives the verifier source from the circuit, prover config and
setup frontier level, with the inits/teardowns top bits set by the circuit
geometry and the wrap guest's 16 MiB address space. The proof bundle supplies
the program's final PC to the manifest. The generator derives the setup
runtime hash from the generated setup data contract.
The projects are `generated_contracts/pessimistic_conjecture/merged/` and
`generated_contracts/ethproofs_soundcalc/merged/`. Both share the contract,
calldata and control producers and use level-9 setup frontiers. The pessimistic
wrap has a 2^21 trace and a cap of 8. The Ethproofs wrap has a 2^22 trace, a
cap of 16 and four internal WHIR rounds. A successful verifier call reports the
statement to the registry supplied at deployment and returns the same 64 bytes. See the
[L1 wrap README](generated_contracts/README.md)
for generation, deployment, file-backed proof submission and rejection controls.

## Setup commitments

The constructor takes the registry address, setup address, setup runtime hash
and final PC as immutables. It rejects a zero registry and requires setup code
with an `EXTCODEHASH` matching the supplied hash. The constructor encodes the
final PC as a little-endian u32. The fallback passes that word to the decoder,
repeats the hash check before copying setup bytes, and places the setup address
in `SETUP_ADDRESS_PTR` for the Yul readers.

WHIR authenticates each setup opening to a level-9 frontier node. The GKR
transcript absorbs the setup cap image. The proof omits the upper siblings, so
generation checks that reducing the whole frontier yields the trusted setup cap.

For independent verification, take the physical node ranges from each mode's
`MEMORY_LAYOUT.md` and decode the setup frontier in order. Pad each 25-byte
digest to 32 bytes on the right, then reduce adjacent pairs with Keccak256,
truncating and right-padding each parent until the cap level. Serialize the
resulting cap as eight little-endian u32 words per digest. Compare it with the
cap image in the setup data contract and the trusted circuit setup cap.
Reproduce the GKR term table from the circuit and compare its packed bytes with
the setup data contract. The runtime hash covers the full code, including the
frontier, cap image and GKR term table. Compare it with the generator's output
for the intended program. Reducing the frontier verifies its relation to the
cap and leaves the other runtime bytes unauthenticated.

Before approving a verifier, compare its creation bytecode with the compiled
artifact and decode its constructor arguments. Check the registry and setup
addresses against the intended deployments and the runtime hash and final PC
against the program's generated manifest. Check that the code at the
selected setup address has that runtime hash. `deploy.sh` chooses CreateX, so the
verifier's CREATE2 address depends on all four constructor arguments. The
registry must authorize the verifier by `msg.sender` and check `auxInput`
against the intended recursion chain.

`auxInput` is the hash of the programs of the chain; the state of the chain is in
the registers that follow it (x26..x29: three proof counters, then the
milestones, see `full_statement_verifier::recursion_chain`). The verifier checks
that state itself, before the rest of the proof: the milestones must be one of the
two values that `ChainMilestones::permitted_on_l1` lists for the soundness mode
the verifier was generated for, the counter of the compression proofs (x28) must
equal `compression_proofs_on_l1` of that mode, and the chain must have at most
`MAX_RECURSION_LAYERS_ON_L1` recursion layers (the proofs of verifier programs:
one per milestone bit plus the three counters). The state is not reported to the
registry.

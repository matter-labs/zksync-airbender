#![cfg_attr(not(any(test, feature = "proof_utils")), no_std)]

pub use verifier_common;

pub mod definitions;
#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub mod delegation_circuits_setups;
#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub mod soundness_modes;
#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub use soundness_modes::{ethproofs_soundcalc, pessimistic_conjecture};

#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub mod delegation_params;
#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub mod imports;
#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub mod unified_circuit_statement;
#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub mod unrolled_circuit_params;
#[cfg(feature = "verifiers")]
pub mod unrolled_proof_statement;

#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
pub mod statement_common;

#[cfg(feature = "proof_utils")]
pub mod program_proof;

#[cfg(feature = "host_utils")]
pub mod host_utils;
pub mod recursion_chain;

#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
mod verifier_imports {
    pub(super) use crate::recursion_chain::{
        RecursionChain, VerifiedProof, RECURSION_CHAIN_REGISTER_WORDS,
    };
    pub(super) use core::mem::MaybeUninit;
    pub(super) use verifier_common::blake2s_u32::{
        BLAKE2S_BLOCK_SIZE_U32_WORDS, BLAKE2S_DIGEST_SIZE_U32_WORDS,
    };
    pub(super) use verifier_common::errors::ErrorCreator;
    pub(super) use verifier_common::field::baby_bear::base::BabyBearField;
    pub(super) use verifier_common::field::baby_bear::ext4::BabyBearExt4;
    pub(super) use verifier_common::field::Field;
    pub(super) use verifier_common::non_determinism_source::NonDeterminismSource;
    pub(super) use verifier_common::prover::definitions::{GKRExternalChallenges, MerkleTreeCap};
    pub(super) use verifier_common::transcript::Blake2sBufferingTranscript;
    pub(super) use verifier_common::DelegationCircuitSetupData;
}

#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
use self::verifier_imports::*;

use verifier_common::cs::definitions::{
    NUM_EMPTY_BITS_FOR_RAM_TIMESTAMP, NUM_TIMESTAMP_COLUMNS_FOR_RAM, TIMESTAMP_COLUMNS_NUM_BITS,
};
#[cfg(any(feature = "verifiers", feature = "unified_verifier_only"))]
use verifier_common::prover;

pub const MAX_CYCLES: u64 = const {
    let max_unique_timestamps =
        1u64 << (TIMESTAMP_COLUMNS_NUM_BITS as usize * NUM_TIMESTAMP_COLUMNS_FOR_RAM);

    max_unique_timestamps >> NUM_EMPTY_BITS_FOR_RAM_TIMESTAMP
};

// Single source of truth lives in `verifier_common` so the prover and verifier provably
// grind/check the same number of bits
pub use verifier_common::MEMORY_DELEGATION_POW_BITS;

// Here we have to enumerate the longest possible chain of programs that can be verified(!)
// AND how such program is being pre-processed - in the unrolled or unified manner
// (on which machine the verifier actually runs):
// - base program - it can be preprocessed as either unrolled or unified, but it's not tracked
//
// - recursive verifier, that verifies unrolled proofs, and that verifies the verifier of base program.
// - recursive verifier, that verifies unrolled proofs, and that verifies itself.
// Such verifiers always uses Blake precompile also, and can be preprocessed into unrolled or unified machine,
// but it is mutually exclusive with some other options
//
// Then there is recursive verifier, that verifies uninifed proofs.
// Such verifiers can use Blake precompiles or not, and we have to list them explicitly.
// All of them are only expected to be preprocessed into unified machines
//
// - recursive verifier, that verified uninifed proofs, and that verifies the verifier of base program, has Blake precompiles in input, and uses Blake precompile
// - recursive verifier, that verifies uninifed proofs, and that verifies itself, has Blake precompiles in input, and uses Blake precompile
// - recursive verifier, that verifies uninifed proofs, and that verifies itself, has Blake precompiles in input, and uses software Blake
// - recursive verifier, that verifies uninifed proofs, and that verifies itself, has NO Blake precompiles in input, and uses software Blake
// - (only in one of the soundness modes) recursive verifier, that verifies uninifed proofs, and that verifies itself,
//      has NO Blake precompiles in input, and uses software Blake, and has different circuit size/LDE

// We do NOT have to count the program that is proven using large field settings as it is verified in L1.
// In the diagram below we enumerate all possible options for the longest chain for our tracker,
// ignoring the base as base always start and initializes it

// Also account for mutual exclusion: we can share some positions, but concrete set of binaries
// will make our chain sound

// Chains that we want in practice (the ones that `prover_pipeline` produces).
//
// Every box below is one proof: a verifier program and the machine it is preprocessed for.
// `[N]` is the position at which this program is recorded, by the next program down the
// chain when it verifies this proof. `(xK)` is how many proofs of the program a chain has.
// The programs at [1], [3] and [5] verify their own proofs, so these positions have a counter;
// the programs at [0], [2], [4] and [6] have one proof per chain, and the tracker keeps
// one bit for each of them (`recursion_chain::ChainMilestones`).
//
//                 base program, preprocessed as unrolled (full ISA)
//                 recorded as the base of the chain, not at a position
//                                        |
//               +------------------------+------------------------+
//               | one or more unrolled layers                     | no unrolled layers
//               v                                                 |
//   [0] verifier of the unrolled base proof                       |
//       preprocessed as unrolled, Blake precompile (x1)           |
//               |                                                 |
//               v                                                 |
//   [1] verifier of unrolled recursion proofs                     |
//       preprocessed as unrolled, Blake precompile (x0 or more)   |
//               |                                                 |
//               v                                                 v
//   [2] verifier of unrolled recursion proofs       [2] verifier of the unrolled base proof
//       preprocessed as unified, Blake precompile       preprocessed as unified, Blake precompile
//       (x1)                                            (x1)
//               |                                                 |
//               +------------------------+------------------------+
//                                        v
//   [3] verifier of unified proofs that have Blake delegation
//       preprocessed as unified 2^23, Blake precompile (x1 or more, until convergence)
//                                        |
//                                        v
//   [4] verifier of unified proofs that have Blake delegation
//       preprocessed as unified 2^23, software Blake (x1)
//                                        |
//                                        v
//   [5] verifier of unified proofs without delegation (compression)
//       preprocessed as unified 2^23, software Blake
//       (x1 for the pessimistic conjecture, x2 for ethproofs soundcalc)
//                                        |
//               +------------------------+------------------------+
//               | pessimistic conjecture                          | ethproofs soundcalc
//               v                                                 |
//   [6] verifier of unified proofs without delegation             |
//       preprocessed as unified 2^22 LDE 16, software Blake (x1)  |
//               |                                                 |
//               v                                                 v
//   L1 wrap: verifier of the 2^22 proof,            L1 wrap: verifier of the 2^23 proof,
//   large field, verified on L1, not tracked        large field, verified on L1, not tracked
//
// The two programs at [2] exclude each other: each of them is the first program of a chain
// that is preprocessed as unified, and everything that differs between the branches is at
// positions 0 and 1, that can not be written any more once position 2 is.
// A base program that is preprocessed as unified would enter at [2] too, through the verifier
// of a unified base proof; the pipeline does not produce such a chain today.
//
// Proofs per position that the L1 wrap ends with, for `u` unrolled layers and `r` proofs at
// [3]. In registers it is four words: the counters of [1], [3], [5], then the milestones.
//
//                              [0]  [1]   [2]  [3]  [4]  [5]  [6]
//   pessimistic,  u >= 1:       1   u-1    1    r    1    1    1
//   pessimistic,  u == 0:       0    0     1    r    1    1    1
//   ethproofs,    u >= 1:       1   u-1    1    r    1    2    0
//   ethproofs,    u == 0:       0    0     1    r    1    2    0
//
// A chain can also stop earlier: after the unrolled layers, after [3] or after the last
// compression proof. Then the last program is recorded by whoever verifies its proof.
//
// The L1 verifier of a soundness mode accepts only the milestones of the rows above
// (`ChainMilestones::permitted_on_l1`) with their number of proofs at [5]
// (`recursion_chain::compression_proofs_on_l1`), and at most `MAX_RECURSION_LAYERS_ON_L1`
// proofs over all the positions (`recursion_chain::check_chain_state_on_l1`).

// The positions themselves, and the sizes of the tracker, are constants of `recursion_chain`:
// nothing outside of the tracker names a position, a statement only tells it the kind of the
// proof that it verified (`recursion_chain::VerifiedProof`).

/// Whether this build of the verifier hashes via the Blake2s delegation (the precompile):
/// on RISC-V it is the `blake2_with_compression` feature as `verifier_common` resolves it.
/// A guest that verifies unrolled proofs can only be built with it, see
/// `unrolled_proof_statement::verify_full_statement_for_unrolled_circuits`.
pub const USE_BLAKE_DELEGATION: bool = matches!(
    verifier_common::BLAKE_MODE,
    verifier_common::BlakeMode::Compression
);

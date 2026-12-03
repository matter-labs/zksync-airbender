//! Multi-batch aggregation: one statement over several final unified-layer proofs.
//!
//! A batch proof leaves the final unified layer with a recursion chain that depends on how many
//! unrolled layers its batch needed (zero, one, or at least two), so proofs of the same program
//! can carry different chains. The aggregation statement therefore does not require equal
//! chains. It reads an accepted chain set from the ND source, checks that every verified proof's
//! chain is in that set, and commits to the set in its own output chain:
//!
//! - `output[0..8]`: keccak-256 over the proofs' outputs `out_i[0..8]`, as little-endian words,
//!   in order. Each base program writes its 32-byte public input to x10..x17 as little-endian
//!   words, so this equals `keccak256(abi.encodePacked(public_inputs))`.
//! - `output[8..16]`: `RecursionChain::begin(accepted_chains_commitment(set))`. The layer that
//!   verifies this proof extends the chain with the aggregation program's `end_params`, so a
//!   verifier that pins the aggregated chain pins both the accepted set and this program.
//!
//! The returned chain of a verified proof (`verify_one(..)[8..16]`) already includes the
//! `end_params` of the program that proof belongs to, so an input proof of any other program
//! cannot match an accepted chain.

use crate::recursion_chain::RecursionChain;
use verifier_common::errors::ErrorCreator;
use verifier_common::field::baby_bear::base::BabyBearField;
use verifier_common::non_determinism_source::NonDeterminismSource;
use verifier_common::transcript::Blake2sBufferingTranscript;

/// Fewest proofs one aggregation statement covers. A single proof needs no aggregation and keeps
/// the single-batch public input encoding.
pub const MIN_AGGREGATED_PROOFS: u32 = 2;
/// Most proofs one aggregation statement covers.
pub const MAX_AGGREGATED_PROOFS: u32 = 1024;
/// Most chains the accepted set may hold.
pub const MAX_ACCEPTED_CHAINS: u32 = 8;

const CHAIN_WORDS: usize = 8;

/// Commitment to an accepted chain set: `blake2s(len || chain_0 || .. || chain_{len-1})`, with
/// the recursion chain's rounds variant. The order of `chains` is part of the commitment.
#[must_use]
pub fn accepted_chains_commitment<const REDUCED_ROUNDS: bool>(
    chains: &[[u32; CHAIN_WORDS]],
) -> [u32; CHAIN_WORDS] {
    let mut hasher = Blake2sBufferingTranscript::<REDUCED_ROUNDS>::new();
    hasher.absorb(&[chains.len() as u32]);
    for chain in chains {
        hasher.absorb(chain);
    }
    hasher.finalize_reset().0
}

/// The output chain of an aggregation statement over `chains`.
#[must_use]
pub fn aggregated_output_chain<const REDUCED_ROUNDS: bool>(
    chains: &[[u32; CHAIN_WORDS]],
) -> RecursionChain<REDUCED_ROUNDS> {
    RecursionChain::begin(&accepted_chains_commitment::<REDUCED_ROUNDS>(chains))
}

/// Verify the aggregation statement read from `nd_source`:
///
/// 1. `num_proofs` (`MIN_AGGREGATED_PROOFS..=MAX_AGGREGATED_PROOFS`);
/// 2. `num_chains` (`1..=MAX_ACCEPTED_CHAINS`) followed by that many 8-word chains;
/// 3. `num_proofs` proof streams, each consumed by `verify_one`.
///
/// `verify_one` is the unified recursion-layer verifier of the guest's soundness mode. Malformed
/// framing and a chain outside the accepted set panic, like the other statement-level checks.
pub fn verify_aggregated_unified_recursion_layers<
    I: NonDeterminismSource<BabyBearField>,
    E: ErrorCreator,
    const REDUCED_ROUNDS: bool,
>(
    nd_source: &mut I,
    mut verify_one: impl FnMut(&mut I) -> Result<[u32; 16], E::Error>,
) -> Result<[u32; 16], E::Error> {
    let num_proofs = nd_source.read_word();
    assert!(
        (MIN_AGGREGATED_PROOFS..=MAX_AGGREGATED_PROOFS).contains(&num_proofs),
        "aggregation covers {MIN_AGGREGATED_PROOFS}..={MAX_AGGREGATED_PROOFS} proofs"
    );
    let num_chains = nd_source.read_word();
    assert!(
        (1..=MAX_ACCEPTED_CHAINS).contains(&num_chains),
        "aggregation accepts 1..={MAX_ACCEPTED_CHAINS} recursion chains"
    );
    let num_chains = num_chains as usize;
    let mut accepted = [[0u32; CHAIN_WORDS]; MAX_ACCEPTED_CHAINS as usize];
    for chain in accepted.iter_mut().take(num_chains) {
        for word in chain.iter_mut() {
            *word = nd_source.read_word();
        }
    }
    let accepted = &accepted[..num_chains];

    let mut hasher = reduced_keccak::Keccak32::new();
    for _ in 0..num_proofs {
        let output = verify_one(nd_source)?;
        // Compared word by word: the verifier runtime has no memcmp.
        let mut is_accepted = false;
        for chain in accepted {
            let mut equal = true;
            for i in 0..CHAIN_WORDS {
                equal &= chain[i] == output[CHAIN_WORDS + i];
            }
            is_accepted |= equal;
        }
        assert!(
            is_accepted,
            "aggregated proof's recursion chain is not in the accepted set"
        );
        hasher.update(&output[..CHAIN_WORDS]);
    }

    let mut result = [0u32; 16];
    result[..CHAIN_WORDS].copy_from_slice(&hasher.finalize());
    result[CHAIN_WORDS..]
        .copy_from_slice(&aggregated_output_chain::<REDUCED_ROUNDS>(accepted).hash());
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use verifier_common::errors::DebugErrorCreator;
    use verifier_common::non_determinism_source::U32WordNonDeterminismSource;

    const ACCEPTED: [[u32; 8]; 3] = [[1; 8], [2; 8], [3; 8]];

    fn output(public_input: u32, chain: [u32; 8]) -> [u32; 16] {
        let mut output = [0u32; 16];
        output[..8].copy_from_slice(&[public_input; 8]);
        output[8..].copy_from_slice(&chain);
        output
    }

    /// Frames `outputs` as an aggregation stream whose proofs are a single marker word each, and
    /// runs the statement with a `verify_one` that maps a marker to its output.
    fn run(accepted: &[[u32; 8]], outputs: &[[u32; 16]]) -> [u32; 16] {
        let mut stream = vec![outputs.len() as u32, accepted.len() as u32];
        stream.extend(accepted.iter().flatten());
        stream.extend(0..outputs.len() as u32);
        let mut it = stream.into_iter();
        let result = verify_aggregated_unified_recursion_layers::<_, DebugErrorCreator, true>(
            &mut it,
            |nd| Ok(outputs[nd.read_word() as usize]),
        )
        .unwrap();
        assert_eq!(it.next(), None, "the statement consumes the whole stream");
        result
    }

    #[test]
    fn outputs_hash_matches_keccak_of_le_bytes() {
        use sha3::Digest;
        let outputs = [output(7, ACCEPTED[0]), output(9, ACCEPTED[2])];
        let result = run(&ACCEPTED, &outputs);

        let mut bytes = Vec::new();
        for output in &outputs {
            for word in &output[..8] {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
        }
        let digest = sha3::Keccak256::digest(&bytes);
        let expected: Vec<u32> = digest
            .as_chunks::<4>()
            .0
            .iter()
            .map(|chunk| u32::from_le_bytes(*chunk))
            .collect();
        assert_eq!(&result[..8], expected.as_slice());
        assert_eq!(
            result[8..],
            aggregated_output_chain::<true>(&ACCEPTED).hash()
        );
    }

    #[test]
    fn mixed_accepted_chains_aggregate() {
        let outputs = [
            output(1, ACCEPTED[0]),
            output(2, ACCEPTED[1]),
            output(3, ACCEPTED[2]),
        ];
        run(&ACCEPTED, &outputs);
    }

    #[test]
    #[should_panic(expected = "not in the accepted set")]
    fn chain_outside_the_set_is_rejected() {
        run(&ACCEPTED, &[output(1, ACCEPTED[0]), output(2, [4; 8])]);
    }

    #[test]
    #[should_panic(expected = "aggregation covers")]
    fn single_proof_is_rejected() {
        run(&ACCEPTED, &[output(1, ACCEPTED[0])]);
    }

    #[test]
    #[should_panic(expected = "aggregation accepts")]
    fn empty_accepted_set_is_rejected() {
        run(&[], &[output(1, ACCEPTED[0]), output(2, ACCEPTED[0])]);
    }

    #[test]
    fn commitment_binds_the_set_and_its_order() {
        let commitment = accepted_chains_commitment::<true>(&ACCEPTED);
        assert_ne!(
            commitment,
            accepted_chains_commitment::<true>(&ACCEPTED[..2])
        );
        assert_ne!(
            commitment,
            accepted_chains_commitment::<true>(&[ACCEPTED[1], ACCEPTED[0], ACCEPTED[2]])
        );
    }
}

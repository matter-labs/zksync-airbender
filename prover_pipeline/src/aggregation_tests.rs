//! Multi-batch aggregation over the committed chain fixtures. `unified` took no unrolled layer
//! and `unrolled_unified` took one, so together they cover proofs on different recursion paths.

use super::*;
use full_statement_verifier::aggregation::aggregated_output_chain;
use full_statement_verifier::host_utils::native_verify_aggregation_in_mode;

fn source() -> ProgramSource {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    ProgramSource::legacy_binaries_from_bin(root.join("examples/basic_fibonacci/app.bin"))
}

fn fixture(mode: SoundnessMode, chain: &str) -> ProofArtifact {
    proof_fixtures::read_file(proof_fixtures::chain_artifact(mode.file_suffix(), chain))
}

/// The two committed final unified-layer artifacts of `mode`, on different recursion paths.
fn mixed_path_inputs(mode: SoundnessMode) -> [ProofArtifact; 2] {
    [fixture(mode, "unified"), fixture(mode, "unrolled_unified")]
}

/// The aggregation stream for this process's native verifier.
fn native_stream(accepted: &[[u32; 8]], inputs: &[ProofArtifact]) -> Vec<u32> {
    build_aggregation_stream(
        accepted,
        inputs.iter().map(|artifact| {
            build_unified_stream(
                &artifact.setups,
                &artifact.proof,
                verifier_common::BLAKE_MODE,
            )
        }),
    )
}

#[test]
fn native_aggregation_accepts_mixed_recursion_paths() {
    for &mode in SoundnessMode::ALL {
        let accepted = unified_verification_chain_hashes_in_mode(&source(), mode).unwrap();
        let inputs = mixed_path_inputs(mode);
        let outputs = inputs
            .iter()
            .map(|artifact| verify_artifact_in_mode(artifact, &source(), mode).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(&outputs[0][8..], accepted[0].as_slice(), "{mode:?}");
        assert_eq!(&outputs[1][8..], accepted[1].as_slice(), "{mode:?}");

        let output = native_verify_aggregation_in_mode(native_stream(&accepted, &inputs), mode)
            .unwrap_or_else(|error| panic!("{mode:?}: {error}"));
        let public_inputs = outputs
            .iter()
            .map(|output| output[..8].try_into().unwrap())
            .collect::<Vec<[u32; 8]>>();
        assert_eq!(
            output[..8],
            aggregated_public_input(&public_inputs),
            "{mode:?}"
        );
        assert_eq!(
            output[8..],
            aggregated_output_chain::<USE_REDUCED_BLAKE2_ROUNDS>(&accepted).hash(),
            "{mode:?}"
        );
    }
}

#[test]
fn native_aggregation_rejects_a_chain_outside_the_set() {
    let mode = SoundnessMode::PessimisticConjecture;
    let accepted = unified_verification_chain_hashes_in_mode(&source(), mode).unwrap();
    let inputs = mixed_path_inputs(mode);
    // Only the no-unrolled-layer chain: the second input's one-layer chain is not accepted.
    let error = native_verify_aggregation_in_mode(native_stream(&accepted[..1], &inputs), mode)
        .unwrap_err();
    assert!(error.contains("panic"), "{error}");
    // A full set still verifies the same stream, so the rejection is the set's.
    native_verify_aggregation_in_mode(native_stream(&accepted, &inputs), mode).unwrap();
}

#[test]
fn single_batch_l1_chain_hash_matches_committed_compression_chain() {
    for &mode in SoundnessMode::ALL {
        let hashes = l1_verification_chain_hashes_in_mode(&source(), mode).unwrap();
        // The compression fixture continues `unified`, which took no unrolled layer.
        assert_eq!(
            hashes.single_batch[0],
            fixture(mode, "compression").chain_hash,
            "{mode:?}"
        );
        assert!(
            !hashes.single_batch.contains(&hashes.aggregated),
            "{mode:?}"
        );
    }
}

#[test]
fn trusted_params_cover_the_aggregated_chain() {
    let mode = SoundnessMode::PessimisticConjecture;
    let trusted = compute_trusted_params(
        &source(),
        mode,
        ProofTarget::Compression,
        ProverBackend::Cpu,
    )
    .unwrap();
    // The aggregated L1 chain from the trusted records alone (`resolve` panics on a missing
    // record) equals the one recomputed from the program and the checked-in guests.
    let from_trusted = expected_aggregated_chain_end_params(
        ProofTarget::Compression,
        mode,
        3 + compression_schedule(mode).len(),
        &mut |program| Ok(trusted.resolve(program).end_params),
    )
    .unwrap();
    assert_eq!(
        rebuild_chain(&from_trusted).unwrap().hash(),
        l1_verification_chain_hashes_in_mode(&source(), mode)
            .unwrap()
            .aggregated
    );
}

#[test]
fn aggregated_public_input_is_keccak_of_packed_inputs() {
    // `keccak256(abi.encodePacked(a, b))` of two bytes32 values, as L1 computes it for a range.
    let a: [u8; 32] = std::array::from_fn(|i| i as u8);
    let b: [u8; 32] = std::array::from_fn(|i| 0xff - i as u8);
    let words = |bytes: &[u8; 32]| -> [u32; 8] {
        std::array::from_fn(|i| u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap()))
    };
    let expected = keccak256(&[a, b].concat());
    assert_eq!(
        aggregated_public_input(&[words(&a), words(&b)]),
        words(&expected)
    );
}

#[test]
#[ignore = "proves the aggregation and final unified layers on the CPU (x86-64 JIT host, minutes)"]
fn cpu_aggregation_proves_and_verifies() {
    let mode = SoundnessMode::PessimisticConjecture;
    let inputs = mixed_path_inputs(mode);
    let mut prover = ProgramProver::new(
        source(),
        ProgramProverConfig {
            soundness_mode: mode,
            target: ProofTarget::RecursionUnified,
            backend: ProverBackend::Cpu,
            aggregation: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(
        prover.aggregate(&inputs[..1]).is_err(),
        "one batch is not aggregated"
    );

    let artifact = prover.aggregate(&inputs).unwrap();
    let claim = artifact.aggregation.clone().unwrap();
    assert_eq!(claim.public_inputs.len(), 2);
    assert_eq!(artifact.batch_id, inputs[0].batch_id);
    assert_eq!(artifact.chain_end_params.len(), 3);

    let output = verify_artifact_in_mode(&artifact, &source(), mode).unwrap();
    assert_eq!(output[..8], aggregated_public_input(&claim.public_inputs));
    assert_eq!(output[8..], artifact.chain_hash);
    assert_eq!(prover.verify(&artifact).unwrap(), output);

    let mut tampered = artifact.clone();
    tampered
        .aggregation
        .as_mut()
        .unwrap()
        .public_inputs
        .swap(0, 1);
    let error = verify_artifact_in_mode(&tampered, &source(), mode).unwrap_err();
    assert!(error.contains("claimed batch public inputs"), "{error}");

    let mut unlabelled = artifact;
    unlabelled.aggregation = None;
    assert!(verify_artifact_in_mode(&unlabelled, &source(), mode).is_err());
}

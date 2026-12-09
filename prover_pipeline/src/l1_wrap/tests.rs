use super::*;
use crate::compression_tests::{compression_artifact, empty_gkr_proof, program};
use prover::definitions::FinalRegisterValue;

fn result() -> L1WrapResult {
    let external_challenges_pow_bits =
        prover::gkr::prover_config::example_configs::l1_wrap::EXTERNAL_CHALLENGES_POW_BITS;
    let mut proof = empty_gkr_proof();
    proof.whir_proof.whir_schedule =
        prover::gkr::prover_config::example_configs::l1_wrap::pessimistic_packed_prover_config()
            .whir_schedule;
    L1WrapResult {
        proof,
        operation_mode: OperationMode::SingleChunk {
            external_challenges_pow_bits,
            register_final_state: [FinalRegisterValue {
                value: 0,
                last_access_timestamp: 0,
            }; 32],
            final_pc: 4,
            final_timestamp: 16,
        },
    }
}

fn wrapped_artifact() -> ProofArtifact {
    let mut checkpoint = compression_artifact(ProofTarget::Compression, 6);
    checkpoint.target = ProofTarget::L1;
    checkpoint.l1 = Some(L1Bundle::from_result(result()));
    checkpoint
}

fn unused_source() -> ProgramSource {
    ProgramSource::elf("must-not-read.elf")
}

#[test]
fn malformed_l1_envelopes_fail_verify_and_continuation_before_loading_programs() {
    validate_artifact_envelope(&wrapped_artifact()).unwrap();
    let mutations: &[(&str, fn(&mut ProofArtifact))] = &[
        ("l1 bundle", |a| a.l1 = None),
        ("production single-chunk operation", |a| {
            a.l1.as_mut().unwrap().operation_mode = OperationMode::MultipleChunks
        }),
        ("production single-chunk operation", |a| {
            if let OperationMode::SingleChunk {
                external_challenges_pow_bits,
                ..
            } = &mut a.l1.as_mut().unwrap().operation_mode
            {
                *external_challenges_pow_bits -= 1;
            }
        }),
        ("WHIR schedule", |a| {
            a.l1.as_mut().unwrap().proof.whir_proof.whir_schedule =
                prover::gkr::prover_config::example_configs::l1_wrap::ethproofs_packed_prover_config().whir_schedule
        }),
        ("non-L1", |a| a.target = ProofTarget::Compression),
        ("reduced-machine family", |a| {
            a.proof = crate::compression_tests::empty_proof()
        }),
    ];
    for (expected, mutate) in mutations {
        let mut checkpoint = wrapped_artifact();
        mutate(&mut checkpoint);
        assert!(verify_artifact_in_mode(
            &checkpoint,
            &unused_source(),
            SoundnessMode::PessimisticConjecture,
            None
        )
        .unwrap_err()
        .contains(expected));
        // A continuation accepts the artifact's mode before its request checks.
        assert!(checkpoint
            .validate_expected_mode(SoundnessMode::PessimisticConjecture)
            .and_then(|()| validate_continuation_request(&checkpoint, ProofTarget::L1))
            .unwrap_err()
            .contains(expected));
        // The session's own verify checks the same envelope before checking the program or
        // reaching the backend.
        let mut session = ProgramProver {
            source: unused_source(),
            program: program(),
            exit_pc: 0,
            config: ProgramProverConfig {
                target: checkpoint.target,
                ..Default::default()
            },
            backend: BackendImpl::Cpu(PipelineBackend::new(&ProgramProverConfig {
                worker_threads: Some(1),
                ..Default::default()
            })),
            fsv: FsvPrograms::load(
                ProofTarget::Base,
                prover::definitions::SoundnessMode::DEFAULT,
                false,
            ),
        };
        let error = session.verify(&checkpoint).unwrap_err();
        assert!(error.contains(expected), "{expected}: {error}");
    }
}

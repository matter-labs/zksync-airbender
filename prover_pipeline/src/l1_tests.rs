use super::*;
use execution_prover::OperationMode;
use full_statement_verifier::recursion_chain::{
    compression_proofs_on_l1, ChainMilestones, RECURSION_CHAIN_STATE_FIRST_REGISTER,
};
use setups::unrolled_circuits::{
    unified_reduced_machine_proth120_2_21, unified_reduced_machine_proth120_2_22,
};
use std::fs;

fn source() -> ProgramSource {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    ProgramSource::legacy_binaries_from_bin(root.join("examples/basic_fibonacci/app.bin"))
}

#[test]
fn ethproofs_l1_wrap_gkr_security_margins() {
    use ::prover::cs::{definitions::NUM_REGISTERS, gkr_compiler::GKRCircuitArtifact};
    use ::prover::field::Proth120;
    use ::prover::gkr::prover_config::{
        example_configs::l1_wrap, pow_bits, BaseSoundness, ProximityRegime,
    };
    use ::prover::transcript::{Keccak256Transcript, Transcript};

    let circuit: GKRCircuitArtifact<Proth120> = serde_json::from_str(include_str!(
        "../../circuit_defs/unrolled_circuits/unified_reduced_machine_proth120_2_22/generated/layout.json"
    ))
    .expect("embedded 2^22 Proth120 unified layout");
    let config = l1_wrap::ethproofs_packed_prover_config();
    assert_eq!(circuit.trace_len, 1 << config.trace_len_log2);
    let BaseSoundness::Ethproofs(ProximityRegime::JohnsonBound { m }) = config.base_soundness
    else {
        panic!("Ethproofs L1 wrap uses a Johnson base");
    };
    assert_eq!(m, 3);
    let loss =
        ((f64::from(m) + 0.5) * 2.0_f64.powf(config.base_lde_factor_log2() as f64 / 2.0)).log2();
    let sampler = Keccak256Transcript::CHALLENGE_POINT_MASS;
    let challenge_bits = f64::from(sampler.random_bits) - f64::from(sampler.max_preimages).log2();
    let lookup_pow = config.lookup_challenges_pow_bits::<_, _, Keccak256Transcript>(&circuit);
    assert_eq!(lookup_pow, 14);
    let shared_pow = l1_wrap::EXTERNAL_CHALLENGES_POW_BITS.max(lookup_pow);
    assert_eq!(shared_pow, 20);

    let lookup_degree = pow_bits::lookup_identity_degree(&circuit);
    let lookup_bits = challenge_bits + f64::from(shared_pow) - (lookup_degree as f64).log2() - loss;
    assert!(lookup_bits >= 100.0, "lookup: {lookup_bits:.9} bits");

    let keys_per_row =
        circuit.memory_layout.ram_access_sets.len() + 1 + circuit.memory_layout.teardown_sets.len();
    let memory_degree = circuit.trace_len * keys_per_row + NUM_REGISTERS + 1;
    let memory_bits =
        challenge_bits + f64::from(shared_pow) - (memory_degree as f64).log2() - 2.0 - loss;
    assert!(
        memory_bits >= 100.0,
        "single-instance memory: {memory_bits:.9} bits"
    );
}

/// Setup-tree level pinned by the wrap verifier.
const SETUP_FRONTIER_LEVEL: usize = 9;

/// Recommits the L1 wrap setup (setup only, no proof), checks its cap against the committed
/// reference wrap proof, and writes the `2^SETUP_FRONTIER_LEVEL` setup-tree nodes at that
/// level, in physical order, for the verifier_evm setup frontier.
#[test]
#[ignore = "recommits both L1 wrap setups and writes their EVM setup frontiers"]
fn export_l1_wrap_setup_frontier() {
    for &mode in SoundnessMode::ALL {
        export_setup_frontier(mode);
    }
}

fn export_setup_frontier(mode: SoundnessMode) {
    use ::prover::field::Proth120;
    use ::prover::gkr::whir::coset_commit::CosetByCosetBaseCommitment;
    use ::prover::merkle_trees::keccak256_for_everything_tree::Keccak256MerkleTreeWithCap;
    use ::prover::worker::Worker;

    let artifact: ProofArtifact =
        proof_fixtures::read_file(proof_fixtures::chain_artifact(mode.file_suffix(), "l1"));
    let bundle = artifact.l1.expect("L1 artifact contains the wrap bundle");
    bundle.validate().expect("committed L1 wrap bundle");
    let setup_commitment = &bundle.proof.whir_proof.setup_commitment;

    let rom = ::prover::common_constants::rom::L1_WRAP_ROM;
    let (mut binary, mut text) =
        load_fsv(&FsvDescriptor::compression(mode, FsvProfile::L1Wrap)).into_words();
    setups::pad_bytecode_for_proving_with_rom(&mut binary, rom);
    setups::pad_bytecode_for_proving_with_rom(&mut text, rom);
    let worker = Worker::new();
    let setup = match mode {
        SoundnessMode::PessimisticConjecture => {
            unified_reduced_machine_proth120_2_21::l1_wrap::l1_wrap_setup(&binary, &text, &worker)
        }
        SoundnessMode::EthproofsSoundnessCalc => {
            unified_reduced_machine_proth120_2_22::l1_wrap::l1_wrap_setup(&binary, &text, &worker)
        }
    };
    let config =
        ::prover::gkr::prover_config::example_configs::l1_wrap::packed_prover_config_in_mode(mode);
    let pack_log2 = config.pack_log2();
    let twiddles = ::prover::fft::Twiddles::new(1 << (config.trace_len_log2 + pack_log2), &worker);
    let inputs: Vec<&[Proth120]> = setup
        .setup
        .hypercube_evals
        .iter()
        .map(|column| &column[..])
        .collect();
    let (commitment, frontier) =
        CosetByCosetBaseCommitment::<Proth120, Keccak256MerkleTreeWithCap>::commit_packed_with_level_nodes(
            &inputs,
            &twiddles,
            config.lde_factor(),
            config.base_oracles_values_per_leaf().trailing_zeros() as usize,
            config.cap_size,
            config.trace_len_log2,
            pack_log2,
            SETUP_FRONTIER_LEVEL,
            &worker,
        );
    let cap = setup_commitment.commitment.cap.cap.clone();
    assert_eq!(
        commitment.get_cap().cap,
        cap,
        "recommitted setup differs from the reference proof's setup cap"
    );
    let digests: Vec<String> = frontier
        .iter()
        .map(|d| d.iter().map(|w| format!("{w:08x}")).collect())
        .collect();
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../verifier_evm/debug_data")
        .join(mode.file_suffix())
        .join("setup_frontier.json");
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(
        &path,
        format!(
            "{}\n",
            serde_json::to_string_pretty(&serde_json::json!({
                "level": SETUP_FRONTIER_LEVEL,
                "cap_size": config.cap_size,
                "digests": digests,
            }))
            .unwrap()
        ),
    )
    .expect("writes the setup frontier");
    println!("wrote {} ({} digests)", path.display(), frontier.len());
}

#[test]
fn cpu_compression_rejects_tampered_streams() {
    let artifact: ProofArtifact = proof_fixtures::read_file(proof_fixtures::chain_artifact(
        "pessimistic_conjecture",
        "compression",
    ));
    let stream = build_unified_stream(
        &artifact.setups,
        &artifact.proof,
        BlakeMode::BlakeSpecialOpcodes,
    );
    let verify = |stream| {
        native_verify_unified_compression_in_mode(stream, SoundnessMode::PessimisticConjecture)
    };
    verify(stream.clone()).unwrap();
    let count_end = stream.len()
        - 2
        - full_statement_verifier::recursion_chain::RECURSION_CHAIN_PREIMAGE_U32_WORDS;
    let count_start = count_end - full_statement_verifier::definitions::DELEGATION_TYPES.len();
    for offset in count_start..count_end {
        let mut bad = stream.clone();
        assert_eq!(bad[offset], 0);
        bad[offset] = 1;
        assert!(verify(bad).unwrap_err().contains("no delegation proofs"));
    }
    let mut trailing = stream.clone();
    trailing.push(7);
    assert!(verify(trailing).unwrap_err().contains("trailing"));
    let truncated = stream[..stream.len() - 1].to_vec();
    assert!(verify(truncated).is_err());
    let mut flipped = stream;
    flipped[(CompressionProfile::Final.cap_size(SoundnessMode::PessimisticConjecture) - 1) * 8] ^=
        1;
    assert!(verify(flipped).is_err());
}

#[test]
#[should_panic(expected = "Ethproofs Compression instance count must be in 1..=3")]
fn ethproofs_compression_rejects_four_instances() {
    use full_statement_verifier::unified_circuit_statement::verify_unified_circuit_recursion_layer_sec_100_compression_ethproofs_soundcalc;
    use prover::field::{
        baby_bear::base::BabyBearField, baby_bear::ext4::BabyBearExt4, FieldExtension,
    };

    let artifact: ProofArtifact = proof_fixtures::read_file(proof_fixtures::chain_artifact(
        "ethproofs_soundcalc",
        "compression",
    ));
    let setup_words: usize = artifact
        .setups
        .values()
        .map(|params| params.flattened_setup_caps().len())
        .sum();
    let challenge_words = <BabyBearExt4 as FieldExtension<BabyBearField>>::DEGREE
        * prover::definitions::GKRExternalChallenges::<BabyBearField, BabyBearExt4>::TOTAL_CHALLENGES;
    let count_offset =
        setup_words + 3 * artifact.proof.register_final_values.len() + 3 + challenge_words;
    let mut stream = build_unified_stream(
        &artifact.setups,
        &artifact.proof,
        BlakeMode::BlakeSpecialOpcodes,
    );
    assert_eq!(stream[count_offset], 1);
    stream[count_offset] = 4;
    stream.truncate(count_offset + 1);
    let _ = verify_unified_circuit_recursion_layer_sec_100_compression_ethproofs_soundcalc::<
        _,
        verifier_common::errors::DebugErrorCreator,
        { verifier_common::USE_REDUCED_BLAKE2_ROUNDS },
    >(&mut stream.into_iter());
}

#[test]
fn supplied_standard_records_refuse_an_l1_chain_without_recomputation() {
    let artifact: ProofArtifact = proof_fixtures::read_file(proof_fixtures::chain_artifact(
        "pessimistic_conjecture",
        "compression",
    ));
    let source = source();
    let loaded = load_and_validate_program(&source, &artifact).unwrap();
    let mut trusted = TrustedParams {
        schema_version: 1,
        program_hash: fsv_digest(&loaded.bin_u32, &loaded.text_u32).0,
        soundness_mode: SoundnessMode::PessimisticConjecture,
        programs: vec![],
    };
    let mut layer = 0;
    expected_chain_end_params(
        artifact.target,
        artifact.soundness_mode,
        artifact.chain_end_params.len(),
        &artifact.blake_unrolled,
        &artifact.blake_bridge,
        &artifact.blake_final,
        artifact.compression_exit,
        &mut |program| {
            let end_params = artifact.chain_end_params[layer];
            layer += 1;
            let (hash, machine, exit_pc) = match program {
                ChainProgram::User => (
                    trusted.program_hash,
                    SetupMachine::UnrolledFullUnsigned,
                    find_binary_exit_point(&loaded.bin_u32)?,
                ),
                ChainProgram::Fsv(_, _, _, _, SetupMachine::Compression(_)) => {
                    return Ok(end_params)
                }
                ChainProgram::Fsv(program, profile, blake, exit, machine) => {
                    let guest = load_fsv(&FsvDescriptor {
                        profile,
                        exit,
                        ..FsvDescriptor::new(trusted.soundness_mode, program, blake)
                    });
                    (
                        fsv_digest(guest.bin(), guest.text()).0,
                        machine,
                        find_binary_exit_point(guest.bin())?,
                    )
                }
            };
            if !trusted
                .programs
                .iter()
                .any(|r| r.program_hash == hash && r.machine == machine)
            {
                trusted.programs.push(TrustedProgramParams {
                    program_hash: hash,
                    machine,
                    setups: Setups::new(),
                    exit_pc,
                    end_params,
                });
            }
            Ok(end_params)
        },
    )
    .unwrap();
    // These deliberately incomplete caller-trusted records cover the earlier
    // Standard chain; no L1 setup record may be synthesized on the caller's behalf.
    let encoded = serde_json::to_vec(&trusted).unwrap();
    let trusted: TrustedParams = serde_json::from_slice(&encoded).unwrap();
    let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        verify_artifact_with_trusted_params_in_mode(
            &artifact,
            &source,
            trusted.soundness_mode,
            Some(&trusted),
        )
    }))
    .expect_err("missing L1 records must refuse");
    let message = failure
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| failure.downcast_ref::<&str>().copied())
        .unwrap_or_default();
    assert!(
        message.contains("trusted params have no record for this program hash and machine"),
        "{message}"
    );
}

/// End parameters that tell the programs of a chain apart, without recomputing their setups.
fn program_tags() -> impl FnMut(ChainProgram) -> Result<[u32; 8], String> {
    let mut tags = BTreeMap::new();
    move |program| {
        let name = match program {
            ChainProgram::User => "user".to_string(),
            ChainProgram::Fsv(program, profile, blake, fsv_exit, machine) => {
                format!("{program:?} {profile:?} {blake:?} {fsv_exit:?} {machine:?}")
            }
        };
        let next = tags.len() as u32 + 1;
        Ok([*tags.entry(name).or_insert(next); 8])
    }
}

/// The positions of the diagram in `full_statement_verifier/src/lib.rs` that a chain records.
fn recorded_positions(chain: &FsvRecursionChain) -> Vec<usize> {
    let (_, positions) = chain.end_params().split_first().unwrap();
    (0..positions.len())
        .filter(|&position| positions[position] != [0; 8])
        .collect()
}

/// The chains of the pipeline have three hashes per target and mode, for 0, 1 and 2+ unrolled
/// layers, and end where the diagram says, in a state that the L1 verifier of the mode accepts.
/// The last path ends at the bound of the L1 verifier: with `u >= 1` unrolled layers and one
/// unified round a chain has `u + 5` recursion layers in both modes ([0], `u - 1` at [1], [2],
/// [3], [4] and two compression proofs, at [5] and [5] or at [5] and [6]).
#[test]
fn recursion_paths_follow_the_chain_diagram() {
    let max_unrolled_layers = MAX_RECURSION_LAYERS_ON_L1 as usize - 5;
    for &mode in SoundnessMode::ALL {
        let mut end_params = program_tags();
        let mut paths =
            |target| recursion_paths(mode, target, FsvExit::Plain, &mut end_params).unwrap();
        let unified = paths(ProofTarget::RecursionUnified);
        let l1 = paths(ProofTarget::L1);
        // the wrap reports the chain of the last compression proof
        assert_eq!(paths(ProofTarget::Compression), l1, "{mode:?}");

        let compression_tail: &[usize] = match mode {
            SoundnessMode::PessimisticConjecture => &[2, 3, 4, 5, 6],
            SoundnessMode::EthproofsSoundnessCalc => &[2, 3, 4, 5],
        };
        let [no_unrolled, unrolled] = *ChainMilestones::permitted_on_l1(mode);
        let compression_proofs = compression_proofs_on_l1(mode);
        for (paths, tail, milestones, compression_proofs) in [
            (
                &unified,
                &[2, 3][..],
                [
                    ChainMilestones::Unified,
                    ChainMilestones::UnrolledThenUnified,
                ],
                0,
            ),
            (
                &l1,
                compression_tail,
                [no_unrolled, unrolled],
                compression_proofs,
            ),
        ] {
            let ranges: Vec<_> = paths
                .iter()
                .map(|path| path.unrolled_layers.clone())
                .collect();
            assert_eq!(ranges, [0..=0, 1..=1, 2..=max_unrolled_layers], "{mode:?}");

            let heads: [&[usize]; 3] = [&[], &[0], &[0, 1]];
            let states = [
                [0, 1, compression_proofs, milestones[0].to_register_value()],
                [0, 1, compression_proofs, milestones[1].to_register_value()],
                [1, 1, compression_proofs, milestones[1].to_register_value()],
            ];
            for ((path, head), state) in paths.iter().zip(heads).zip(states) {
                let positions = recorded_positions(&path.chain);
                assert_eq!(positions, [head, tail].concat(), "{mode:?}");
                assert_eq!(path.chain.record().1, state, "{mode:?}");
            }
        }

        let mut all = unified
            .iter()
            .chain(&l1)
            .map(RecursionPath::chain_hash)
            .collect::<Vec<_>>();
        all.sort();
        all.dedup();
        assert_eq!(all.len(), 6, "{mode:?}: chain hashes must be distinct");
    }
}

/// The recursion paths of basic_fibonacci, derived from the program and the checked-in fsv
/// binaries, are the chains of its committed proofs: `unified` took no unrolled layer and
/// `unrolled_unified` one; `compression` continues `unified`, and `l1` wraps `compression`. The
/// final registers of `l1` are the chain hash (x18..x25), which the EVM verifier returns as
/// `auxInput` (the second half of `verified_mark.hex`), and the chain state (x26..x29). A proof
/// can take more unified recursion rounds than the one of a path, which counts at [3] only.
#[test]
fn recursion_paths_match_committed_chain_fixtures() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    for &mode in SoundnessMode::ALL {
        let fixture = |chain| -> ProofArtifact {
            proof_fixtures::read_file(proof_fixtures::chain_artifact(mode.file_suffix(), chain))
        };
        // the fixtures are proven with the plain compression exit
        let unified = recursion_paths_in_mode(
            &source(),
            mode,
            ProofTarget::RecursionUnified,
            FsvExit::Plain,
        )
        .unwrap();
        let l1 = recursion_paths_in_mode(&source(), mode, ProofTarget::L1, FsvExit::Plain).unwrap();
        assert_eq!(unified.len(), 3, "{mode:?}");
        assert_eq!(l1.len(), 3, "{mode:?}");

        let matches = |path: &RecursionPath, chain: &FsvRecursionChain| {
            assert_eq!(path.chain.end_params(), chain.end_params(), "{mode:?}");
            let (hash, mut state) = chain.record();
            assert_eq!(path.chain_hash(), hash, "{mode:?}");
            assert!(state[1] >= 1, "{mode:?}: unified recursion rounds");
            state[1] = 1;
            assert_eq!(path.chain.record().1, state, "{mode:?}");
        };
        matches(&unified[0], &fixture("unified").chain);
        matches(&unified[1], &fixture("unrolled_unified").chain);
        matches(&l1[0], &fixture("compression").chain);
        let wrapped = fixture("l1");
        matches(&l1[0], &wrapped.chain);

        let Some(L1Bundle {
            operation_mode:
                OperationMode::SingleChunk {
                    register_final_state,
                    ..
                },
            ..
        }) = wrapped.l1
        else {
            panic!("{mode:?}: the l1 fixture carries no single-chunk wrap");
        };
        let aux_input: [u32; 8] = std::array::from_fn(|i| register_final_state[18 + i].value);
        assert_eq!(l1[0].chain_hash(), aux_input, "{mode:?}");
        let chain_state: [u32; RECURSION_CHAIN_REGISTER_WORDS] = std::array::from_fn(|i| {
            register_final_state[RECURSION_CHAIN_STATE_FIRST_REGISTER + i].value
        });
        assert_eq!(chain_state, wrapped.chain.record().1, "{mode:?}");
        check_chain_state_on_l1(mode, &chain_state).unwrap();

        let verified_mark = fs::read_to_string(
            root.join("verifier_evm/debug_data")
                .join(mode.file_suffix())
                .join("verified_mark.hex"),
        )
        .unwrap();
        let verified_mark = verified_mark.trim();
        assert_eq!(verified_mark.len(), 128, "{mode:?}");
        let aux_input_hex: String = chain_hash_bytes32(&l1[0].chain_hash())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(verified_mark[64..], aux_input_hex, "{mode:?}");
    }
}

/// The masking exit makes the repeatable compression guest another program, at [5] of the
/// Ethproofs chains: the three L1 paths keep their unrolled layers and chain states but get three
/// other hashes. Every position a unified chain records is the same for both exits, so the
/// unified hashes are unaffected. A unified chain has no compression guest to take the masking
/// exit, and the conjecture mode has no masking guest; both are errors.
#[test]
fn zk_compression_exit_changes_only_the_l1_chain_hashes() {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let mut end_params = program_tags();
    let mut paths = |target, exit| recursion_paths(mode, target, exit, &mut end_params);
    let unified = paths(ProofTarget::RecursionUnified, FsvExit::Plain).unwrap();
    let plain = paths(ProofTarget::L1, FsvExit::Plain).unwrap();
    let zk = paths(ProofTarget::L1, FsvExit::ZkMasking).unwrap();
    assert_eq!((unified.len(), plain.len(), zk.len()), (3, 3, 3));
    let error = paths(ProofTarget::RecursionUnified, FsvExit::ZkMasking).unwrap_err();
    assert!(error.contains("has no compression guest"), "{error}");

    for ((unified_path, plain_path), zk_path) in unified.iter().zip(&plain).zip(&zk) {
        assert_eq!(zk_path.unrolled_layers, plain_path.unrolled_layers);
        assert_eq!(zk_path.chain.record().1, plain_path.chain.record().1);
        assert!(plain
            .iter()
            .all(|path| path.chain_hash() != zk_path.chain_hash()));
        let (zk_user, zk_positions) = zk_path.chain.end_params().split_first().unwrap();
        let (plain_user, plain_positions) = plain_path.chain.end_params().split_first().unwrap();
        assert_eq!(zk_user, plain_user);
        let changed: Vec<usize> = (0..zk_positions.len())
            .filter(|&position| zk_positions[position] != plain_positions[position])
            .collect();
        assert_eq!(changed, [5]);
        let (unified_user, unified_positions) =
            unified_path.chain.end_params().split_first().unwrap();
        assert_eq!(zk_user, unified_user);
        for position in recorded_positions(&unified_path.chain) {
            assert_eq!(zk_positions[position], unified_positions[position]);
        }
    }

    let error = l1_verification_chain_hashes_in_mode(
        &source(),
        SoundnessMode::PessimisticConjecture,
        FsvExit::ZkMasking,
    )
    .unwrap_err();
    assert!(
        error.contains("no compression guest with the ZkMasking exit"),
        "{error}"
    );
}

/// With the checked-in guests: the L1 chain hashes of basic_fibonacci in the Ethproofs mode are
/// those of the build of the compression guest that the exit selects, three per exit, and no
/// two alike.
#[test]
fn l1_chain_hashes_follow_the_compression_exit() {
    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let [plain, zk] = [FsvExit::Plain, FsvExit::ZkMasking]
        .map(|exit| l1_verification_chain_hashes_in_mode(&source(), mode, exit).unwrap());
    let mut all = [plain, zk].concat();
    all.sort();
    all.dedup();
    assert_eq!(all.len(), 6);
}

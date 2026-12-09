//! Regenerate the L1 wrap verifier and its ignored negative controls from the canonical bundle.
mod common;
use common::MERGED_VERIFIER;
use full_statement_verifier::recursion_chain::{
    check_chain_state_on_l1, compression_proofs_on_l1, ChainMilestones,
};
use prover::definitions::SoundnessMode;
use sha3::{Digest, Keccak256};

/// Read the bundle's final PC and check the wrap inputs, including the compiled top bits.
fn checked_final_pc(
    mode: SoundnessMode,
    proof: &common::Proof,
    operation_mode: &prover::gkr::prover::OperationMode,
) -> u32 {
    let prover::gkr::prover::OperationMode::SingleChunk {
        external_challenges_pow_bits,
        final_pc,
        ..
    } = operation_mode
    else {
        panic!("expected single-chunk operation mode");
    };
    assert_eq!(
        prover::gkr::prover_config::example_configs::l1_wrap::EXTERNAL_CHALLENGES_POW_BITS,
        *external_challenges_pow_bits,
        "pinned external PoW floor must match proof aux"
    );
    assert_eq!(
        common::final_pc(mode),
        *final_pc,
        "wrap program exit PC must match proof aux"
    );
    assert_eq!(
        common::INITS_TEARDOWNS_TOP_BITS,
        &proof.inits_and_teardowns_top_bits[..],
        "pinned inits/teardowns top bits must match the proof"
    );
    *final_pc
}

fn generated_sources(mode: SoundnessMode) -> Vec<(String, String)> {
    let (circuit, proof, operation_mode) = common::load(mode);
    let config = common::prover_config(mode);
    let pc = checked_final_pc(mode, &proof, &operation_mode);
    let (level, nodes) = common::setup_frontier(mode);
    let params = verifier_evm::encoding::FormatParams {
        setup_frontier_level: level,
    };
    let contracts = verifier_evm::generate_wrap_verifier(
        &circuit,
        &config,
        mode,
        &params,
        common::INITS_TEARDOWNS_TOP_BITS,
        &proof.whir_proof.setup_commitment.commitment.cap.cap,
        &nodes,
    );
    let source = &contracts.verifier_sol;
    let contract = &contracts.setup_contract;
    let runtime = contract.runtime();
    assert_eq!(contract.initcode.len(), runtime.len() + 12);
    assert!(runtime.len() <= 24_576 && contract.initcode.len() <= 49_152);
    assert_eq!(runtime[0], 0);
    let frontier_end = 1 + nodes.len() * common::DIGEST_BYTES;
    let frontier: Vec<_> = nodes
        .iter()
        .flat_map(verifier_evm::encoding::digest_wire)
        .collect();
    assert_eq!(&runtime[1..frontier_end], frontier);
    let cap_image: Vec<_> = proof
        .whir_proof
        .setup_commitment
        .commitment
        .cap
        .cap
        .iter()
        .flatten()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let table_start = frontier_end + cap_image.len();
    assert_eq!(&runtime[frontier_end..table_start], cap_image);
    assert_eq!(runtime.len() - table_start, 3353);

    assert_eq!(Keccak256::digest(runtime)[..], contract.runtime_hash);
    let manifest = common::setup_manifest(level, contract, pc);
    let manifest_json: serde_json::Value = serde_json::from_str(&manifest).unwrap();
    assert_eq!(manifest_json["final_pc"], pc);
    assert_eq!(
        manifest_json["contract"]["initcode_hash"],
        format!("0x{}", hex::encode(Keccak256::digest(&contract.initcode)))
    );
    assert!(source.contains("ptr := add(SEED_PTR(), __TEMPLATE_GKR_CACHE_OFFSET)"));
    assert!(source.contains("__TEMPLATE_GKR_CACHE_OFFSET         = 448;"));
    assert!(source.contains("__TEMPLATE_GKR_SEED_BYTES           = 32 * 34;"));
    let common::pow::PowLeadingZeros {
        external,
        batching,
        queries,
        folding,
        ood,
    } = common::pow::leading_zeros(&circuit, &proof, &operation_mode, &config);
    eprintln!("PoW leading zeros: external={external}, batching={batching}, queries={queries:?}, folding={folding:?}, OOD={ood:?}");
    let schedule = config.whir_schedule.queries_pow_bits_per_round();
    assert!(
        external < u64::BITS && batching < u64::BITS,
        "negative control needs a difficulty within the calldata nonce width"
    );
    for (&zeros, &bits) in queries.iter().zip(&schedule) {
        assert!(zeros >= bits, "honest proof misses query PoW");
    }
    let frontier_copy = source
        .lines()
        .find(|line| line.contains("extcodecopy(mload(SETUP_ADDRESS_PTR), 0,"))
        .unwrap();
    let frontier_code_offset = "__TEMPLATE_SETUP_FRONTIER_CODE_OFFSET";
    assert_eq!(frontier_copy.matches(frontier_code_offset).count(), 1);
    let shifted_frontier_read = source.replacen(
        frontier_copy,
        &frontier_copy.replace(
            frontier_code_offset,
            &format!("add({frontier_code_offset}, 1)"),
        ),
        1,
    );
    let mut negative = vec![
        ("shifted_frontier_read".into(), shifted_frontier_read),
        (
            "external_pow".into(),
            raised_difficulty(source, "__TEMPLATE_EXTERNAL_POW_BITS", external + 1),
        ),
        (
            "batching_pow".into(),
            raised_difficulty(source, "__TEMPLATE_WHIR_BATCH_POW_BITS", batching + 1),
        ),
    ];
    for (round, &zeros) in queries.iter().enumerate() {
        // The raised difficulty (zeros + 1) must fit the 64-bit calldata nonce width.
        // Cover the final default arm too.
        assert!(
            zeros < u64::BITS,
            "query PoW control cannot exceed the calldata nonce width"
        );
        let selector = if round + 1 == queries.len() {
            "default".to_owned()
        } else {
            format!("case {round}")
        };
        negative.push((
            format!("query_pow_{round}"),
            raised_query_difficulty(source, &selector, schedule[round], zeros + 1),
        ));
        if !folding[round].is_empty() {
            let zeros = *folding[round].iter().max().unwrap();
            let bits = if round == 0 {
                config.whir_schedule.base_round.folding_pow_bits
            } else {
                config.whir_schedule.internal_rounds[round - 1].folding_pow_bits
            };
            assert!(
                folding[round].iter().all(|&z| z >= bits),
                "honest proof misses folding PoW"
            );
            assert!(
                zeros < u64::BITS,
                "folding PoW control cannot exceed the calldata nonce width"
            );
            negative.push((
                format!("folding_pow_{round}"),
                raised_round_difficulty(source, &selector, "fold_pow_bits", bits, zeros + 1),
            ));
        }
        if let Some(Some(zeros)) = ood.get(round) {
            // Round r commits intermediate oracle r+1; its OOD draw happens here.
            let bits = config.whir_schedule.internal_rounds[round].ood_pow_bits;
            assert!(*zeros >= bits, "honest proof misses OOD PoW");
            assert!(
                *zeros < u64::BITS,
                "OOD PoW control cannot exceed the calldata nonce width"
            );
            negative.push((
                format!("ood_pow_{round}"),
                raised_round_difficulty(source, &selector, "ood_pow_bits", bits, zeros + 1),
            ));
        }
    }
    // Recursion chain state: the reference proof ends a chain that the verifier of its mode
    // accepts. The controls permit the state of the other mode in place of the proof's one,
    // expect one compression proof less than the chain has, and move the layer bound just
    // below the chain (rejected) and onto it (accepted).
    let chain_state = common::chain_state(&operation_mode);
    let layers = check_chain_state_on_l1(mode, &chain_state)
        .expect("the reference proof must end a chain that its verifier accepts");
    let other_mode = *SoundnessMode::ALL
        .iter()
        .find(|other| **other != mode)
        .unwrap();
    assert!(check_chain_state_on_l1(other_mode, &chain_state).is_err());
    let milestones = chain_state[chain_state.len() - 1];
    let index = ChainMilestones::permitted_on_l1(mode)
        .iter()
        .position(|permitted| permitted.to_register_value() == milestones)
        .unwrap();
    let other_milestones = ChainMilestones::permitted_on_l1(other_mode)[index];
    negative.extend([
        (
            "chain_milestones".to_owned(),
            replaced_constant(
                source,
                &format!("__TEMPLATE_CHAIN_MILESTONES_{index}"),
                other_milestones.to_register_value(),
            ),
        ),
        (
            "compression_proofs".to_owned(),
            replaced_constant(
                source,
                "__TEMPLATE_CHAIN_COMPRESSION_PROOFS",
                compression_proofs_on_l1(mode) - 1,
            ),
        ),
        (
            "recursion_layers".to_owned(),
            replaced_constant(source, "__TEMPLATE_MAX_RECURSION_LAYERS", layers - 1),
        ),
        (
            RECURSION_LAYERS_AT_BOUND.to_owned(),
            replaced_constant(source, "__TEMPLATE_MAX_RECURSION_LAYERS", layers),
        ),
    ]);
    let mut files = Vec::new();
    // Share the compiler settings, omitting the main project's test file permissions.
    let foundry = include_str!("forge/foundry.toml")
        .split("fs_permissions")
        .next()
        .unwrap();
    for (name, control) in negative {
        assert_one_changed_line(source, &control);
        files.push((format!("negative/{name}/src/GkrWhirVerifier.sol"), control));
        files.push((format!("negative/{name}/foundry.toml"), foundry.to_owned()));
        files.push((
            format!("negative/{name}/src/IVerificationRegistry.sol"),
            contracts.registry_interface_sol.clone(),
        ));
    }
    files.push(("merged/setup.json".into(), manifest));
    files.push((MERGED_VERIFIER.into(), contracts.verifier_sol));
    files.push((
        "merged/src/IVerificationRegistry.sol".into(),
        contracts.registry_interface_sol,
    ));
    files.push(("merged/MEMORY_LAYOUT.md".into(), contracts.memory_layout));
    let data_path = format!("../../../debug_data/{}", mode.file_suffix());
    let folds = config.whir_schedule.fold_steps();
    let padded_round = if folds.last() == Some(&5) {
        "_rejectsRunPad(_finalRound(\"_sumcheck\")); // fold 5: ten fields, then five folding nonces".into()
    } else {
        let round = (1..folds.len())
            .rfind(|&round| !(2 * folds[round] * 123).is_multiple_of(8))
            .expect("a padded internal WHIR sumcheck run");
        format!("_rejectsRunPad(\"whir_{round}_sumcheck\");")
    };
    let controls = include_str!("forge/Merged.t.sol")
        .replace("@CAP_SIZE@", &config.cap_size.to_string())
        .replace("@PADDED_WHIR_ROUND@", &padded_round);
    files.extend([
        (
            "merged/foundry.toml".into(),
            include_str!("forge/foundry.toml").replace("@DATA@", &data_path),
        ),
        (
            "merged/src/TestRegistry.sol".into(),
            include_str!("forge/TestRegistry.sol").into(),
        ),
        (
            "merged/test/MergedBase.sol".into(),
            include_str!("forge/MergedBase.sol").replace("@DATA@", &data_path),
        ),
        ("merged/test/Merged.t.sol".into(), controls),
        (
            "merged/script/SendProof.s.sol".into(),
            include_str!("forge/SendProof.s.sol").replace("@DATA@", &data_path),
        ),
    ]);
    files
}

/// The one control project that accepts the proof: its layer bound is the depth of the chain.
const RECURSION_LAYERS_AT_BOUND: &str = "recursion_layers_at_bound";

// Each control changes one line of the verifier source.
fn assert_one_changed_line(source: &str, control: &str) {
    assert_eq!(source.lines().count(), control.lines().count());
    assert_eq!(
        source
            .lines()
            .zip(control.lines())
            .filter(|(a, b)| a != b)
            .count(),
        1
    );
}

fn replaced_constant(source: &str, name: &str, value: u32) -> String {
    let line = source
        .lines()
        .find(|line| line.contains(&format!("constant {name} ")))
        .unwrap();
    let (prefix, rest) = line.split_once('=').unwrap();
    let (old, suffix) = rest.split_once(';').unwrap();
    assert_ne!(
        value,
        old.trim().parse::<u32>().unwrap(),
        "control must change {name}"
    );
    source.replacen(line, &format!("{prefix}= {value};{suffix}"), 1)
}

fn raised_difficulty(source: &str, name: &str, bits: u32) -> String {
    let line = source
        .lines()
        .find(|line| line.contains(&format!("constant {name} ")))
        .unwrap();
    let (prefix, rest) = line.split_once('=').unwrap();
    let (old, suffix) = rest.split_once(';').unwrap();
    assert!(
        bits > old.trim().parse::<u32>().unwrap(),
        "control must raise PoW"
    );
    source.replacen(line, &format!("{prefix}= {bits};{suffix}"), 1)
}

fn raised_query_difficulty(source: &str, selector: &str, old: u32, new: u32) -> String {
    raised_round_difficulty(source, selector, "pow_bits", old, new)
}

fn raised_round_difficulty(source: &str, selector: &str, name: &str, old: u32, new: u32) -> String {
    let line = source
        .lines()
        .find(|line| line.contains(&format!("{selector} {{ fold :=")))
        .unwrap();
    let target = format!(" {name} := {old}");
    assert_eq!(line.matches(&target).count(), 1);
    source.replacen(
        line,
        &line.replace(&target, &format!(" {name} := {new}")),
        1,
    )
}

#[test]
fn changing_setup_frontier_and_cap_preserves_verifier_source() {
    let mode = SoundnessMode::PessimisticConjecture;
    let (circuit, proof, _) = common::load(mode);
    let config = common::prover_config(mode);
    let params = common::format_params(mode);
    let (_, mut frontier) = common::setup_frontier(mode);
    let cap = &proof.whir_proof.setup_commitment.commitment.cap.cap;
    let generate = |cap: &[[u32; 8]], frontier: &[[u32; 8]]| {
        verifier_evm::generate_wrap_verifier(
            &circuit,
            &config,
            mode,
            &params,
            common::INITS_TEARDOWNS_TOP_BITS,
            cap,
            frontier,
        )
    };
    let original = generate(cap, &frontier);

    frontier[0][0] ^= 1;
    let reduce_levels = (frontier.len().ilog2() - cap.len().ilog2()) as usize;
    let other_cap = verifier_evm::encoding::merkle_reduce(&frontier, reduce_levels);
    assert_ne!(&other_cap, cap);
    let other = generate(&other_cap, &frontier);

    assert_ne!(
        original.setup_contract.runtime_hash,
        other.setup_contract.runtime_hash
    );
    assert_eq!(original.verifier_sol, other.verifier_sol);
}

#[test]
fn generator_rejects_invalid_inputs() {
    use prover::gkr::prover_config::ProverConfig;

    let mode = SoundnessMode::PessimisticConjecture;
    let (circuit, proof, _) = common::load(mode);
    let config = common::prover_config(mode);
    let (_, nodes) = common::setup_frontier(mode);
    let params = common::format_params(mode);
    let cap = &proof.whir_proof.setup_commitment.commitment.cap.cap;
    let generate = |config: &ProverConfig, top: &[u32], cap: &[[u32; 8]], nodes: &[[u32; 8]]| {
        verifier_evm::generate_wrap_verifier(&circuit, config, mode, &params, top, cap, nodes)
    };
    let rejects = |config: &ProverConfig,
                   top: &[u32],
                   cap: &[[u32; 8]],
                   nodes: &[[u32; 8]],
                   expected: &str| {
        let Err(panic) = std::panic::catch_unwind(|| generate(config, top, cap, nodes)) else {
            panic!("generator accepted invalid inputs");
        };
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .unwrap();
        assert!(message.contains(expected), "unexpected panic: {message}");
    };
    for top in [&[0, 0][..], &[1, 0], &[0, 256]] {
        rejects(&config, top, cap, &nodes, "inits/teardowns top bits");
    }
    let mut wrong_frontier = nodes.clone();
    wrong_frontier[0][0] ^= 1;
    let mut wrong_cap = cap.clone();
    wrong_cap[0][0] ^= 1;
    for (cap, nodes) in [
        (cap.as_slice(), wrong_frontier.as_slice()),
        (wrong_cap.as_slice(), nodes.as_slice()),
    ] {
        rejects(
            &config,
            common::INITS_TEARDOWNS_TOP_BITS,
            cap,
            nodes,
            "the setup frontier does not reduce to the setup cap",
        );
    }
    let mut high = config.clone();
    high.whir_schedule.base_round.queries_pow_bits = 64;
    high.whir_schedule.base_round.batching_pow_bits = Some(64);
    generate(&high, common::INITS_TEARDOWNS_TOP_BITS, cap, &nodes);

    high.whir_schedule.base_round.queries_pow_bits = 65;
    rejects(
        &high,
        common::INITS_TEARDOWNS_TOP_BITS,
        cap,
        &nodes,
        "query PoW",
    );
    high.whir_schedule.base_round.queries_pow_bits = 64;
    high.whir_schedule.base_round.batching_pow_bits = Some(65);
    rejects(
        &high,
        common::INITS_TEARDOWNS_TOP_BITS,
        cap,
        &nodes,
        "WHIR batching PoW",
    );
}

fn write(mode: SoundnessMode, rel: &str, content: &str) {
    let p = common::contract_path(mode, rel);
    std::fs::create_dir_all(p.parent().unwrap()).unwrap();
    std::fs::write(&p, content).unwrap();
    eprintln!("wrote {} ({} bytes)", p.display(), content.len());
}

#[test]
#[ignore = "writes committed generated_contracts"]
fn generate_contracts_into_dir() {
    for &mode in SoundnessMode::ALL {
        for (rel, content) in generated_sources(mode) {
            write(mode, &rel, &content);
        }
    }
}

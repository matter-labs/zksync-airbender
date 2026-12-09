use super::fixture_artifact::ChainArtifact;
use super::{canonical_fsv_dir, fsv_stream, load_fsv_exact, FsvRecursionChain, VerifiedFsvProgram};
use crate::recursion_chain::RECURSION_CHAIN_REGISTER_WORDS;
use common_constants::rom::ROM_SECOND_WORD_BITS;
use riscv_transpiler::abstractions::non_determinism::QuasiUARTSource;
use riscv_transpiler::ir::simple_instruction_set::preprocess_bytecode;
use riscv_transpiler::ir::ReducedMachineDecoderConfig;
use riscv_transpiler::jit::JitRunnerRam;
#[cfg(target_arch = "x86_64")]
use riscv_transpiler::jit::{
    Context, DefaultContextImpl, JittedCode, MachineState, MemoryHolder, MopField, TraceChunk,
};
use riscv_transpiler::vm::{
    DelegationsAndFamiliesCounters, RamWithRomRegion, SimpleTape, State, VM,
};
#[cfg(target_arch = "x86_64")]
use riscv_transpiler::vm::{SimpleSnapshotter, RAM};
#[cfg(target_arch = "x86_64")]
use std::ptr::NonNull;
use verifier_common::field::baby_bear::base::BabyBearField;
use verifier_common::fsv_binaries::{
    BlakeMode, FsvDescriptor, FsvExit, FsvProfile, FsvProgram, SoundnessMode,
};

const RAM_CONFIG: JitRunnerRam = JitRunnerRam::Medium;

fn recursion_fixture() -> (VerifiedFsvProgram, Vec<u32>, FsvRecursionChain) {
    let mode = SoundnessMode::PessimisticConjecture;
    let artifact = ChainArtifact::load(mode, "unrolled");
    let descriptor = FsvDescriptor::new(
        mode,
        FsvProgram::UnrolledRecursionLayer,
        BlakeMode::Compression,
    );
    let guest = load_fsv_exact(canonical_fsv_dir(), &descriptor);
    let responses = fsv_stream(&artifact.setups, &artifact.proof, &descriptor);
    (guest, responses, artifact.chain)
}

#[cfg(target_arch = "x86_64")]
fn run_jit(
    guest: &VerifiedFsvProgram,
    responses: Vec<u32>,
    cycles_bound: Option<u32>,
) -> (MachineState, Box<MemoryHolder>, Box<TraceChunk>) {
    let mut source = QuasiUARTSource::new_with_reads(responses);
    let mut context = Context::new(DefaultContextImpl::new(&mut source), RAM_CONFIG);
    let mut memory = MemoryHolder::allocate_zeroed(RAM_CONFIG, Default::default());
    let mut trace = unsafe { Box::<TraceChunk>::new_zeroed().assume_init() };
    let instructions =
        preprocess_bytecode::<ReducedMachineDecoderConfig, false>(guest.unpadded_text());
    let jit = JittedCode::preprocess_bytecode(
        &instructions,
        cycles_bound,
        MopField::BabyBear,
        RAM_CONFIG,
    );
    jit.run(
        &mut context,
        &mut memory,
        NonNull::from(trace.as_mut()),
        guest.bin(),
    );
    (context.take_final_state().unwrap(), memory, trace)
}

#[cfg(target_arch = "x86_64")]
#[test]
fn test_jit_recursive_verifier() {
    let (guest, responses, chain) = recursion_fixture();
    let (state, _, _) = run_jit(&guest, responses, None);
    let registers = state.materialized_registers();
    let (digest, chain_state) = chain.record();
    assert_eq!(registers[18..26], digest, "artifact chain digest mismatch");
    assert_eq!(
        registers[26..30],
        chain_state,
        "artifact chain state mismatch"
    );
}

#[test]
fn test_ensure_proof_correctness() {
    let (guest, responses, chain) = recursion_fixture();
    let instructions =
        preprocess_bytecode::<ReducedMachineDecoderConfig, true>(guest.unpadded_text());
    let tape = SimpleTape::new(&instructions);
    let mut ram = RamWithRomRegion::<ROM_SECOND_WORD_BITS>::from_rom_content(
        guest.bin(),
        RAM_CONFIG.ram_size(),
    );
    let mut source = QuasiUARTSource::new_with_reads(responses);
    let mut state = State::initial_with_counters(DelegationsAndFamiliesCounters::default());

    let finished = VM::<DelegationsAndFamiliesCounters>::run_basic_unrolled::<_, _, _, BabyBearField>(
        &mut state,
        &mut ram,
        &mut (),
        &tape,
        1 << 24,
        &mut source,
    );
    assert!(finished);
    let (digest, chain_state) = chain.record();
    assert_eq!(
        std::array::from_fn::<_, 8, _>(|i| state.registers[18 + i].value),
        digest,
        "artifact chain digest mismatch"
    );
    assert_eq!(
        std::array::from_fn::<_, RECURSION_CHAIN_REGISTER_WORDS, _>(|i| {
            state.registers[26 + i].value
        }),
        chain_state,
        "artifact chain state mismatch"
    );
}

/// Registers and executed cycles of a guest run to its end over `responses`, all of which it
/// has to read.
fn run_to_end(descriptor: &FsvDescriptor, responses: Vec<u32>) -> ([u32; 32], u32) {
    let guest = load_fsv_exact(canonical_fsv_dir(), descriptor);
    let instructions =
        preprocess_bytecode::<ReducedMachineDecoderConfig, true>(guest.unpadded_text());
    let tape = SimpleTape::new(&instructions);
    let mut ram = RamWithRomRegion::<ROM_SECOND_WORD_BITS>::from_rom_content(
        guest.bin(),
        RAM_CONFIG.ram_size(),
    );
    let mut source = QuasiUARTSource::new_with_reads(responses);
    let mut state = State::initial_with_counters(DelegationsAndFamiliesCounters::default());
    let finished = VM::<DelegationsAndFamiliesCounters>::run_basic_unrolled::<_, _, _, BabyBearField>(
        &mut state,
        &mut ram,
        &mut (),
        &tape,
        1 << 24,
        &mut source,
    );
    assert!(finished);
    assert!(source.oracle.is_empty(), "the guest left input unread");
    let cycles =
        (state.timestamp - common_constants::INITIAL_TIMESTAMP) / common_constants::TIMESTAMP_STEP;
    (
        std::array::from_fn(|i| state.registers[i].value),
        cycles as u32,
    )
}

/// The compression guest with the zero-knowledge masking exit over the stream that the pipeline
/// gives it: the proof, then the response to the masking query. It proves the statement of the
/// plain guest and ends with the same registers. The fixture is the proof of the last
/// compression layer, whose one 2^23 trace still has room for the masking cycles.
#[test]
fn masking_exit_compression_guest_matches_the_plain_one_within_its_trace() {
    use riscv_transpiler::oracle::zk_masking::parameters::{
        MAX_MASKING_CYCLES, MIN_MASKING_CYCLES,
    };
    use riscv_transpiler::oracle::zk_masking::{MaskingMemoryLayout, MaskingResponder};
    const TRACE_LEN_LOG2: u32 = 23;

    let mode = SoundnessMode::EthproofsSoundnessCalc;
    let artifact = ChainArtifact::load(mode, "compression");
    let plain = FsvDescriptor::compression(mode, FsvProfile::Compression);
    let masking = FsvDescriptor {
        exit: FsvExit::ZkMasking,
        ..plain
    };
    let proof = fsv_stream(&artifact.setups, &artifact.proof, &plain);
    let (plain_registers, plain_cycles) = run_to_end(&plain, proof.clone());

    let mut responses = proof;
    let layout = MaskingMemoryLayout::for_trace_len_log2(TRACE_LEN_LOG2);
    responses.extend(MaskingResponder::from_os_entropy(layout).masking_stream());
    let (registers, cycles) = run_to_end(&masking, responses);

    assert_eq!(registers[10..], plain_registers[10..]);
    let masking_cycles = cycles - plain_cycles;
    println!("{plain_cycles} cycles, and {masking_cycles} of masking");
    assert!(cycles < 1 << TRACE_LEN_LOG2);
    assert!(
        (MIN_MASKING_CYCLES..=MAX_MASKING_CYCLES).contains(&masking_cycles),
        "{masking_cycles} masking cycles"
    );
    let last_layer_cycles = artifact.proof.executed_cycles();
    assert!(
        last_layer_cycles + u64::from(MAX_MASKING_CYCLES) < 1 << TRACE_LEN_LOG2,
        "{last_layer_cycles} cycles of the last compression layer"
    );
}

#[cfg(target_arch = "x86_64")]
#[test]
#[ignore = "long-running manual consistency test"]
fn run_recursion_and_compare() {
    let (guest, responses, _) = recursion_fixture();
    let instructions =
        preprocess_bytecode::<ReducedMachineDecoderConfig, true>(guest.unpadded_text());
    let tape = SimpleTape::new(&instructions);
    let mut previous_timestamp = 0;

    for cycles in (836_694..1 << 24).step_by(1 << 16) {
        let (jit_state, jit_ram, trace) = run_jit(&guest, responses.clone(), Some(cycles));
        if jit_state.timestamp == previous_timestamp {
            return;
        }
        previous_timestamp = jit_state.timestamp;

        let mut vm_ram = RamWithRomRegion::<ROM_SECOND_WORD_BITS>::from_rom_content(
            guest.bin(),
            RAM_CONFIG.ram_size(),
        );
        let mut vm_state = State::initial_with_counters(DelegationsAndFamiliesCounters::default());
        let mut snapshotter =
            SimpleSnapshotter::<_, ROM_SECOND_WORD_BITS>::new_with_cycle_limit(1 << 30, vm_state);
        let mut source = QuasiUARTSource::new_with_reads(responses.clone());
        VM::<DelegationsAndFamiliesCounters>::run_by_timestamp_bound::<_, _, _, BabyBearField>(
            &mut vm_state,
            &mut vm_ram,
            &mut snapshotter,
            &tape,
            jit_state.timestamp,
            &mut source,
        );
        assert_eq!(
            vm_state,
            jit_state.as_replayer_state(),
            "cycle bound {cycles}"
        );

        for (index, (&value, &timestamp)) in jit_ram
            .memory()
            .iter()
            .zip(jit_ram.timestamps())
            .enumerate()
        {
            let address = (index * size_of::<u32>()) as u32;
            assert_eq!(
                vm_ram.read_word(address, jit_state.timestamp),
                (timestamp, value),
                "RAM address {address:#x} at cycle bound {cycles}",
            );
        }

        let (values, timestamps) = trace.data();
        let vm_tail = &snapshotter.reads_buffer[snapshotter.reads_buffer.len() - values.len()..];
        for (index, ((&(value, (low, high)), &jit_value), &jit_timestamp)) in
            vm_tail.iter().zip(values).zip(timestamps).enumerate()
        {
            let timestamp = (u64::from(high) << 32) | u64::from(low);
            assert_eq!(
                (value, timestamp),
                (jit_value, jit_timestamp),
                "trace index {index} at cycle bound {cycles}"
            );
        }
    }

    panic!("recursive verifier did not finish within the cycle bound");
}

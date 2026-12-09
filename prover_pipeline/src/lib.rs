#![feature(allocator_api)]

//! Backend-generic recursion-pipeline driver for the CLI, built on the
//! proving stack:
//!
//! - CPU proving: `cpu_execution_prover::CpuExecutionProver`.
//! - GPU proving (behind the `gpu` feature): `gpu_execution_prover::ExecutionProver`.
//! - Both assemble with `program_prover::assemble_program_proof`.
//! - Protocol helpers (ND streams, end-params, recursion chain, fsv binaries,
//!   native verification): `full_statement_verifier::host_utils`.
//!
//! The pipeline follows these stages:
//!
//!   base (unrolled, full-unsigned ISA)
//!   → unrolled recursion layers (reduced ISA, fsv verifier binaries) while the
//!     estimated verifier cost stays at/above `unified_switch_cycles()`, or exactly
//!     `RECURSION_UNROLLED_LAYERS` additional layers per invocation when set
//!   → bridge (the unrolled verifier proved in UNIFIED machine mode)
//!   → final (fsv_unified_recursion_layer, unified mode), repeated until the
//!     proof converges to one unified + one delegation proof
//!
//! The fsv verifier programs (`tools/gkr_verifier/full_statement_verifiers`) are read at
//! run time from `FSV_DIR`, else from the source checkout this crate was built from, which
//! does not exist on another machine (CI artifacts, Docker images, a cleaned cargo cache).
//! The `embedded_fsv` feature compiles all of them (both soundness modes, ~51 MB) into the
//! binary instead; `FSV_DIR` is then ignored, so a binary never pairs with programs of
//! another revision. Cargo tracks the embedded files, so rebuilding a program and
//! recompiling picks it up.

mod artifact;
mod guests;
pub use artifact::{ProofArtifact, ARTIFACT_SCHEMA_VERSION};
use guests::{fsv_input, unrolled_verifier_cost, FsvPrograms};
pub use program_prover::{deserialize_from_file, serialize_to_file};
pub use prover::definitions::SoundnessMode;

use clap::ValueEnum;
use execution_prover::{BinaryHandle, ProofProfile};
mod l1_wrap;
use execution_prover_model::circuit_type::{CircuitType, UnrolledCircuitType};
use full_statement_verifier::host_utils::{
    build_unified_stream, build_unrolled_stream, compute_end_params, fsv_digest, load_fsv,
    native_verify_unified_compression_in_mode, native_verify_unified_in_mode,
    native_verify_unrolled_in_mode, recursion_unrolled_layers, unified_switch_cycles,
    FsvRecursionChain,
};
use full_statement_verifier::program_proof::ProgramProof;
use full_statement_verifier::recursion_chain::{
    check_chain_state_on_l1, L1ChainStateError, VerifiedProof, MAX_RECURSION_LAYERS_ON_L1,
    RECURSION_CHAIN_REGISTER_WORDS,
};
pub use l1_wrap::L1Bundle;
use l1_wrap::{
    advance_l1_wrap, validate_artifact_envelope, validate_compression_proof, L1_WRAP_KIND,
};
use riscv_transpiler::oracle::zk_masking::{MaskingMemoryLayout, MaskingResponder};
use riscv_transpiler::vm::FlatResponsesSource;
use serde::{Deserialize, Serialize};
use setups::Setups;
use sha3::{Digest, Keccak256};
use std::alloc::Global;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(test)]
use std::path::Path;
use std::time::Instant;
pub use verifier_common::fsv_binaries::FsvExit;
use verifier_common::fsv_binaries::{BlakeMode, FsvDescriptor, FsvProfile, FsvProgram};

#[cfg(feature = "gpu")]
pub use gpu_execution_prover::MemoryPreset;

/// Serde-friendly mirror of `prover::definitions::SecurityLevel` (which does
/// not derive serde) for the persisted artifact.
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum SecurityLevel {
    Sec100,
}

impl SecurityLevel {
    pub fn to_prover(self) -> prover::definitions::SecurityLevel {
        match self {
            SecurityLevel::Sec100 => prover::definitions::SecurityLevel::Sec100,
        }
    }
}

pub const COMPILED_SECURITY_LEVEL: SecurityLevel = SecurityLevel::Sec100;

// Largest cycle bound a u32 `cycles_bound` can express.
pub const MAX_EXECUTION_CYCLES: usize = u32::MAX as usize;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
pub enum ProofTarget {
    Base,
    RecursionUnrolled,
    RecursionUnified,
    #[value(name = "compression")]
    Compression,
    #[value(name = "l1")]
    L1,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq, ValueEnum)]
pub enum ProverBackend {
    Cpu,
    Gpu,
}

/// Guest RAM sizes the JIT supports.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum RamSize {
    #[value(name = "32mib")]
    Mib32,
    #[value(name = "128mib")]
    Mib128,
    #[default]
    #[value(name = "1gib")]
    Gib1,
    #[value(name = "4gib")]
    Gib4,
}

impl RamSize {
    fn jit(self) -> riscv_transpiler::jit::JitRunnerRam {
        use riscv_transpiler::jit::JitRunnerRam;
        match self {
            Self::Mib32 => JitRunnerRam::Tiny,
            Self::Mib128 => JitRunnerRam::Small,
            Self::Gib1 => JitRunnerRam::Medium,
            Self::Gib4 => JitRunnerRam::Full,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ProgramProverConfig {
    pub soundness_mode: prover::definitions::SoundnessMode,
    pub target: ProofTarget,
    pub backend: ProverBackend,
    /// Cycle limit for the proved program. Proving fails if execution stops before the
    /// program's exit point. `None` compiles no limit check.
    pub cycles_bound: Option<u32>,
    /// Simulate field operations (MOPs) without reducing their inputs.
    /// Use only if every program the session proves never feeds a non-canonical
    /// value into a field operation.
    pub assume_canonical_mop_inputs: bool,
    /// How the repeatable compression guest exits, see [`guest_exit`]. With
    /// [`FsvExit::ZkMasking`] every proof made by that guest is of an execution that ends with
    /// the zero-knowledge masking sequence, on fresh randomness of the operating system. It
    /// needs a target with compression, a soundness mode that has such a guest, and guest RAM
    /// that holds the memory the sequence writes to: [`ProgramProverConfig::validate`].
    pub compression_exit: FsvExit,
    pub ram_size: RamSize,
    /// `None` uses every core.
    pub worker_threads: Option<usize>,
    /// `None` keeps the backend's default.
    pub replay_threads: Option<usize>,
    /// GPU device arena preset; Auto selects according to available device memory.
    #[cfg(feature = "gpu")]
    pub gpu_memory_preset: MemoryPreset,
}

impl Default for ProgramProverConfig {
    fn default() -> Self {
        Self {
            soundness_mode: prover::definitions::SoundnessMode::DEFAULT,
            target: ProofTarget::RecursionUnified,
            backend: default_backend_for_build(),
            cycles_bound: None,
            assume_canonical_mop_inputs: true,
            compression_exit: FsvExit::Plain,
            ram_size: RamSize::default(),
            worker_threads: None,
            replay_threads: None,
            #[cfg(feature = "gpu")]
            gpu_memory_preset: MemoryPreset::Auto,
        }
    }
}

impl ProgramProverConfig {
    /// The checks of the options that depend on each other.
    pub fn validate(&self) -> Result<(), String> {
        if self.compression_exit.is_plain() {
            return Ok(());
        }
        if self.target < ProofTarget::Compression {
            return Err(format!(
                "the {:?} compression exit needs a target with compression, not {:?}",
                self.compression_exit, self.target
            ));
        }
        validate_compression_exit(self.soundness_mode, self.compression_exit)?;
        let masked_bytes = compression_schedule(self.soundness_mode)
            .iter()
            .map(|&(_, profile, _)| masking_layout(profile).total_init_memory_bytes as usize)
            .max()
            .expect("a compression schedule has layers");
        if self.ram_size.jit().ram_size() < masked_bytes {
            return Err(format!(
                "the masking exit writes to the low {masked_bytes} bytes of guest memory, \
                 above the selected RAM size"
            ));
        }
        Ok(())
    }
}

/// The exit of a guest of the chain. Only the repeatable compression guest
/// (`FsvProfile::Compression`) has a choice: the positions of the chain that repeat hold one
/// program, so all the proofs of that guest are of the same build. The first compression layer
/// (the Standard guest) and the L1 wrap guest always have the plain exit.
pub(crate) const fn guest_exit(profile: FsvProfile, compression_exit: FsvExit) -> FsvExit {
    match profile {
        FsvProfile::Compression => compression_exit,
        FsvProfile::Standard | FsvProfile::L1Wrap => FsvExit::Plain,
    }
}

/// A compression guest with this exit has to be built for the mode.
fn validate_compression_exit(mode: SoundnessMode, compression_exit: FsvExit) -> Result<(), String> {
    let guest = FsvDescriptor {
        exit: compression_exit,
        ..FsvDescriptor::compression(mode, FsvProfile::Compression)
    };
    if guest.is_built() {
        Ok(())
    } else {
        Err(format!(
            "no compression guest with the {compression_exit:?} exit is built for {mode:?}"
        ))
    }
}

/// Memory that the masking exit of a guest proven with `profile` may write to.
fn masking_layout(profile: CompressionProfile) -> MaskingMemoryLayout {
    MaskingMemoryLayout::for_trace_len_log2(profile.circuit().get_domain_size_log2())
}

/// The words that a guest with `exit` reads after its input: nothing, or the response to the
/// masking query of the exit sequence. The sequence reads them from the same stream as the
/// proof, and its two writes of the query are ignored by the flat source of the backends.
fn exit_words(exit: FsvExit, profile: CompressionProfile) -> Vec<u32> {
    match exit {
        FsvExit::Plain => Vec::new(),
        FsvExit::ZkMasking => {
            MaskingResponder::from_os_entropy(masking_layout(profile)).masking_stream()
        }
    }
}

/// Where the guest program comes from: the linked ELF, or the `objcopy` dumps of a program
/// committed as-is. The program hashes recorded in the artifact are computed over the same
/// bytes in both cases, so an artifact made from one form verifies against the other.
pub use riscv_transpiler::elf::ProgramSource;

#[derive(Clone, Debug, Serialize, Deserialize, Default)]
pub struct ProofTimingsMs {
    pub total_ms: u64,
    pub base_ms: u64,
    pub unrolled_recursion_ms: Vec<u64>,
    pub unified_recursion_ms: Vec<u64>,
    pub compression_ms: Vec<u64>,
    pub l1_wrap_ms: Option<u64>,
}

/// Summary counts derivable from the stored `ProgramProof`; persisted for
/// quick inspection without loading the proof body.
#[derive(Clone, Debug, Serialize, Deserialize, Default)]
pub struct ProofCounts {
    pub riscv_proof_count: usize,
    pub riscv_proof_count_by_family: Vec<(u32, usize)>,
    pub inits_and_teardowns_proof_count: usize,
    pub delegation_proof_count: usize,
    pub delegation_proof_count_by_type: Vec<(u32, usize)>,
}

impl ProofCounts {
    fn from_proof(proof: &ProgramProof) -> Self {
        Self {
            riscv_proof_count: proof.riscv_proofs.values().map(|v| v.len()).sum(),
            riscv_proof_count_by_family: proof
                .riscv_proofs
                .iter()
                .map(|(k, v)| (*k, v.len()))
                .collect(),
            inits_and_teardowns_proof_count: proof.inits_and_teardown_proofs.len(),
            delegation_proof_count: proof.delegation_proofs.values().map(|v| v.len()).sum(),
            delegation_proof_count_by_type: proof
                .delegation_proofs
                .iter()
                .map(|(k, v)| (*k, v.len()))
                .collect(),
        }
    }
}

// ==============================================================================
// Backend abstraction
// ==============================================================================

pub use execution_prover::{ExecutionKind, L1Proof, L1WrapResult, MachineType};

/// One required op: prove `bin`/`text` (UNPADDED words; backends pad as they
/// need) in the given machine/kind with `nd_words` as the non-determinism
/// stream, returning the assembled `(ProgramProof, Setups)` pair.
pub trait ProveBackend {
    /// Backend precomputations run here, before any timed prove.
    fn register_variants(
        &mut self,
        bin: &[u32],
        text: &[u32],
        variants: &[(ExecutionKind, MachineType, &[ProofProfile], &str)],
        cycles_bound: Option<u32>,
    );

    fn finalize_setup(&mut self);

    fn prove(&mut self, request: ProveRequest<'_>) -> (ProgramProof, Setups);

    fn prove_l1_wrap(&mut self, request: L1WrapRequest<'_>) -> L1WrapResult;

    /// `Setups` of a registered binary and profile, from its precomputations.
    fn setups(
        &mut self,
        kind: ExecutionKind,
        machine: MachineType,
        bin: &[u32],
        text: &[u32],
        profile: ProofProfile,
    ) -> Setups;
}

pub struct L1WrapRequest<'a> {
    pub batch_id: u64,
    pub bin: &'a [u32],
    pub text: &'a [u32],
    pub nd_words: Vec<u32>,
}

/// One prove request. `bin`/`text` are UNPADDED words; backends pad as needed.
pub struct ProveRequest<'a> {
    pub batch_id: u64,
    pub bin: &'a [u32],
    pub text: &'a [u32],
    pub kind: ExecutionKind,
    pub machine: MachineType,
    pub nd_words: Vec<u32>,
    pub profile: ProofProfile,
}

type HandleKey = (u8, u8, [u8; 32]);

fn handle_key(kind: ExecutionKind, machine: MachineType, bin: &[u32], text: &[u32]) -> HandleKey {
    let mut hasher = Keccak256::new();
    hasher.update((bin.len() as u64).to_le_bytes());
    for word in bin.iter().chain(text.iter()) {
        hasher.update(word.to_le_bytes());
    }
    (kind as u8, machine as u8, hasher.finalize().into())
}

struct RegisteredBinary {
    handle: BinaryHandle,
    role: String,
}

struct PipelineBackend<B: execution_prover::backend::ExecutionBackend> {
    prover: execution_prover::ExecutionProver<B>,
    handles: BTreeMap<HandleKey, RegisteredBinary>,
}

impl<B: execution_prover::backend::ExecutionBackend> PipelineBackend<B> {
    fn configuration(
        config: &ProgramProverConfig,
    ) -> execution_prover::ExecutionProverConfiguration<B::Configuration> {
        let defaults = execution_prover::ExecutionProverConfiguration::<B::Configuration>::for_mode(
            config.soundness_mode,
        );
        execution_prover::ExecutionProverConfiguration {
            max_thread_pool_threads: config.worker_threads,
            replay_worker_threads_count: config
                .replay_threads
                .unwrap_or(defaults.replay_worker_threads_count),
            soundness_mode: config.soundness_mode,
            ram_config: config.ram_size.jit(),
            assume_canonical_mop_inputs: config.assume_canonical_mop_inputs,
            ..defaults
        }
    }

    fn new(config: &ProgramProverConfig) -> Self {
        Self::with_configuration(Self::configuration(config))
    }

    fn with_configuration(
        configuration: execution_prover::ExecutionProverConfiguration<B::Configuration>,
    ) -> Self {
        let prover = execution_prover::ExecutionProver::with_configuration(configuration);
        Self {
            prover,
            handles: std::collections::BTreeMap::new(),
        }
    }
}

impl<B: execution_prover::backend::ExecutionBackend> ProveBackend for PipelineBackend<B> {
    fn finalize_setup(&mut self) {
        self.prover.finalize_setup();
    }

    fn register_variants(
        &mut self,
        bin: &[u32],
        text: &[u32],
        variants: &[(ExecutionKind, MachineType, &[ProofProfile], &str)],
        cycles_bound: Option<u32>,
    ) {
        for &(_, _, _, role) in variants {
            log::info!("registering {role}");
        }
        let kinds: Vec<_> = variants
            .iter()
            .map(|&(kind, machine, profiles, _)| (kind, machine, profiles))
            .collect();
        let handles =
            self.prover
                .add_binary_variants(bin.to_vec(), text.to_vec(), &kinds, cycles_bound);
        for (&(kind, machine, _, role), handle) in variants.iter().zip(handles) {
            log::info!("registered {role} with key {handle:?}");
            assert!(
                self.handles
                    .insert(
                        handle_key(kind, machine, bin, text),
                        RegisteredBinary {
                            handle,
                            role: role.to_owned(),
                        },
                    )
                    .is_none(),
                "pipeline binary was registered twice"
            );
        }
    }

    fn prove(&mut self, request: ProveRequest<'_>) -> (ProgramProof, Setups) {
        let ProveRequest {
            batch_id,
            bin,
            text,
            kind,
            machine,
            nd_words,
            profile,
        } = request;
        assert_ne!(
            profile,
            ProofProfile::L1Wrap,
            "ProofProfile::L1Wrap is proven by prove_l1_wrap, not commit_memory_and_prove"
        );
        let registered = &self.handles[&handle_key(kind, machine, bin, text)];
        let handle = registered.handle;
        log::info!(
            "producing proof for {} with key {handle:?}",
            registered.role
        );
        let result = self.prover.commit_memory_and_prove(
            batch_id,
            &handle,
            FlatResponsesSource::new_with_reads(nd_words),
            profile,
        );
        let artifacts = self.prover.program_artifacts(&handle, profile);
        let (proof, setups) = program_prover::assemble_program_proof(&artifacts, result);
        (proof, setups)
    }

    fn prove_l1_wrap(&mut self, request: L1WrapRequest<'_>) -> L1WrapResult {
        let key = handle_key(
            L1_WRAP_KIND,
            MachineType::Reduced,
            request.bin,
            request.text,
        );
        let binary = self
            .handles
            .get(&key)
            .expect("L1Wrap binary was not registered");
        self.prover.prove_l1_wrap(
            request.batch_id,
            &binary.handle,
            FlatResponsesSource::new_with_reads(request.nd_words),
        )
    }

    fn setups(
        &mut self,
        kind: ExecutionKind,
        machine: MachineType,
        bin: &[u32],
        text: &[u32],
        profile: ProofProfile,
    ) -> Setups {
        let registered = &self.handles[&handle_key(kind, machine, bin, text)];
        program_prover::program_setups(&self.prover.program_artifacts(&registered.handle, profile))
    }
}

// ==============================================================================
// Pipeline driver
// ==============================================================================

struct RecursionState {
    stage: ProofTarget,
    l1: Option<L1Bundle>,
    proof: ProgramProof,
    setups: Setups,
    chain_end_params: Vec<[u32; 8]>,
    /// The recursion chain that a verifier of `proof` outputs: the chain that `proof` itself
    /// carries, with the program of `proof` recorded.
    chain: FsvRecursionChain,
    /// Whether `proof` is a base-layer proof (drives fsv-program selection and
    /// stream/verification flavor).
    input_is_base: bool,
    timings: ProofTimingsMs,
    program_cycles: u64,
}

/// A proven layer of the pipeline as its verifier sees it: the end parameters of the layer's
/// program, and the machine it was proven on, which selects the statement that verifies it and
/// with it the kind of proof that the statement names to the recursion chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ChainLayer {
    machine: SetupMachine,
    end_params: [u32; 8],
}

fn layers_end_params(layers: &[ChainLayer]) -> Vec<[u32; 8]> {
    layers.iter().map(|layer| layer.end_params).collect()
}

/// Mirror of what the verifier of a proof made on `machine` does to the recursion chain: it
/// advances the chain with the kind of proof of `machine`, and the chain finds the position
/// of the program. The verifier asserts the walk inside the proven execution; here a step
/// outside of it is an error, raised before a layer that can not be verified is proven.
fn record_chain_layer(
    chain: &mut FsvRecursionChain,
    machine: SetupMachine,
    end_params: &[u32; 8],
) -> Result<(), String> {
    let verified_proof = machine
        .verified_proof()
        .ok_or_else(|| format!("a {machine:?} program can only start a recursion chain"))?;
    chain
        .try_advance(verified_proof, end_params)
        .map_err(|error| {
            format!("recursion chain can not continue with a {machine:?} program: {error:?}")
        })
}

/// Reconstruct the chain for a layer history, which collapses standard unified rounds to one entry.
fn rebuild_chain(layers: &[ChainLayer]) -> Result<FsvRecursionChain, String> {
    let (first, rest) = layers
        .split_first()
        .ok_or_else(|| "artifact chain_end_params is empty".to_string())?;
    let mut chain = FsvRecursionChain::begin(&first.end_params);
    for layer in rest {
        record_chain_layer(&mut chain, layer.machine, &layer.end_params)?;
    }
    Ok(chain)
}

/// The first compression layer verifies the final Standard unified
/// proof; later layers verify the previous Compression proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CompressionRole {
    First,
    Recurrent,
}

fn compression_schedule(
    mode: SoundnessMode,
) -> &'static [(CompressionRole, CompressionProfile, usize); 3] {
    match mode {
        SoundnessMode::PessimisticConjecture => &[
            (CompressionRole::First, CompressionProfile::Step, 2),
            (CompressionRole::Recurrent, CompressionProfile::Step, 1),
            (CompressionRole::Recurrent, CompressionProfile::Final, 1),
        ],
        SoundnessMode::EthproofsSoundnessCalc => &[
            (CompressionRole::First, CompressionProfile::Step, 3),
            (CompressionRole::Recurrent, CompressionProfile::Step, 2),
            (CompressionRole::Recurrent, CompressionProfile::Step, 1),
        ],
    }
}

/// The proving profile is independent of the verifier program's input profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
enum CompressionProfile {
    Step,
    Final,
}

impl CompressionProfile {
    #[cfg(test)]
    const ALL: [Self; 2] = [Self::Step, Self::Final];

    const fn circuit(self) -> UnrolledCircuitType {
        match self {
            Self::Step => UnrolledCircuitType::Unified,
            Self::Final => UnrolledCircuitType::Unified22,
        }
    }

    const fn kind(self) -> ExecutionKind {
        match self {
            Self::Step => ExecutionKind::Unified,
            Self::Final => ExecutionKind::Unified22,
        }
    }

    const fn proof_profile(self) -> ProofProfile {
        match self {
            Self::Step => ProofProfile::Compression,
            Self::Final => ProofProfile::CompressionFinal,
        }
    }

    fn config(self, mode: SoundnessMode) -> prover::gkr::prover_config::ProverConfig {
        self.proof_profile()
            .prover_config(self.circuit().get_domain_size_log2() as usize, mode)
    }

    #[cfg(test)]
    fn cap_size(self, mode: SoundnessMode) -> usize {
        self.config(mode).cap_size
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CompressionStageSpec {
    program: FsvProgram,
    /// The first layer runs the Standard special-opcodes unified verifier;
    /// later layers run the repeatable Compression guest.
    fsv_profile: FsvProfile,
    kind: ExecutionKind,
    profile: ProofProfile,
    setup_machine: SetupMachine,
}

const fn compression_stage(
    role: CompressionRole,
    profile: CompressionProfile,
) -> CompressionStageSpec {
    CompressionStageSpec {
        program: FsvProgram::UnifiedRecursionLayer,
        fsv_profile: match role {
            CompressionRole::First => FsvProfile::Standard,
            CompressionRole::Recurrent => FsvProfile::Compression,
        },
        kind: profile.kind(),
        profile: profile.proof_profile(),
        setup_machine: SetupMachine::Compression(profile),
    }
}

fn advance_to_target(
    backend: &mut dyn ProveBackend,
    fsv: &FsvPrograms,
    mut state: RecursionState,
    target: ProofTarget,
    mode: SoundnessMode,
    batch_id: u64,
) -> RecursionState {
    if state.stage < target && state.stage < ProofTarget::RecursionUnified {
        state = advance_standard_stages(
            backend,
            fsv,
            state,
            target.min(ProofTarget::RecursionUnified),
            batch_id,
        );
    }
    if state.stage < ProofTarget::Compression && target >= ProofTarget::Compression {
        state = advance_compression_stages(backend, fsv, state, mode, batch_id);
    }
    if state.stage < ProofTarget::L1 && target == ProofTarget::L1 {
        state = advance_l1_wrap(backend, fsv, state, batch_id);
    }
    state
}

fn advance_compression_stages(
    backend: &mut dyn ProveBackend,
    fsv: &FsvPrograms,
    mut state: RecursionState,
    mode: SoundnessMode,
    batch_id: u64,
) -> RecursionState {
    assert!(
        unified_recursion_has_converged(&state.proof),
        "compression seed must be a converged unified proof"
    );
    for (layer, &(role, profile, instances)) in compression_schedule(mode).iter().enumerate() {
        let (bin, text) = fsv.compression_program(role);
        let spec = compression_stage(role, profile);
        let start = Instant::now();
        let mut nd_words =
            build_unified_stream(&state.setups, &state.proof, BlakeMode::BlakeSpecialOpcodes);
        nd_words.extend(exit_words(fsv.compression_exit(role), profile));
        let (mut proof, setups) = backend.prove(ProveRequest {
            batch_id,
            bin,
            text,
            kind: spec.kind,
            machine: MachineType::Reduced,
            nd_words,
            profile: spec.profile,
        });
        validate_compression_proof(&proof, profile, instances, mode)
            .unwrap_or_else(|error| panic!("compression layer {layer}: {error}"));
        setups::validate_setups_cap_size(&setups, profile.config(mode).cap_size)
            .unwrap_or_else(|error| panic!("compression layer {layer}: {error}"));
        state.timings.compression_ms.push(elapsed_ms(start));
        proof.set_recursion_chain(&state.chain);
        let end_params = compute_end_params(&setups, proof.final_pc);
        record_chain_layer(&mut state.chain, spec.setup_machine, &end_params)
            .unwrap_or_else(|error| panic!("compression layer {layer}: {error}"));
        state.chain_end_params.push(end_params);
        log::info!(
            "compression layer {layer} ({profile:?}) proved ({} cycles)",
            proof.executed_cycles()
        );
        state.proof = proof;
        state.setups = setups;
    }
    state.stage = ProofTarget::Compression;
    state.input_is_base = false;
    state
}

struct BinaryRegistration {
    kind: ExecutionKind,
    machine: MachineType,
    bin: Vec<u32>,
    text: Vec<u32>,
    cycles_bound: Option<u32>,
    profiles: BTreeSet<ProofProfile>,
}

fn pipeline_registrations(
    loaded: &LoadedProgram,
    target: ProofTarget,
    mode: SoundnessMode,
    cycles_bound: Option<u32>,
    fsv: &FsvPrograms,
) -> BTreeMap<HandleKey, BinaryRegistration> {
    let mut registrations = BTreeMap::<HandleKey, BinaryRegistration>::new();
    let mut add = |kind, machine, (bin, text): (&[u32], &[u32]), cycles_bound, profile| {
        registrations
            .entry(handle_key(kind, machine, bin, text))
            .or_insert_with(|| BinaryRegistration {
                kind,
                machine,
                bin: bin.to_vec(),
                text: text.to_vec(),
                cycles_bound,
                profiles: BTreeSet::new(),
            })
            .profiles
            .insert(profile);
    };
    add(
        ExecutionKind::Unrolled,
        MachineType::FullUnsigned,
        (&loaded.bin_u32, &loaded.text_u32),
        cycles_bound,
        ProofProfile::Standard,
    );
    let mut programs = Vec::new();
    if target > ProofTarget::Base {
        for program in [
            FsvProgram::UnrolledBaseLayer,
            FsvProgram::UnrolledRecursionLayer,
        ] {
            programs.push((
                fsv.words(program, FsvProfile::Standard, SetupMachine::UnrolledReduced),
                ExecutionKind::Unrolled,
                ProofProfile::Standard,
            ));
        }
    }
    if target >= ProofTarget::RecursionUnified {
        for program in [
            FsvProgram::UnrolledBaseLayer,
            FsvProgram::UnrolledRecursionLayer,
            FsvProgram::UnifiedRecursionLayer,
        ] {
            programs.push((
                fsv.words(program, FsvProfile::Standard, SetupMachine::Unified),
                ExecutionKind::Unified,
                ProofProfile::Standard,
            ));
        }
    }
    if target >= ProofTarget::Compression {
        for &(role, profile, _) in compression_schedule(mode) {
            let spec = compression_stage(role, profile);
            let (bin, text) = fsv.compression_program(role);
            programs.push(((bin, text), spec.kind, spec.profile));
        }
    }
    if target == ProofTarget::L1 {
        let guest = fsv
            .compression_wrap
            .as_ref()
            .expect("L1 wrap guest was not loaded");
        let (bin, text) = (guest.bin(), guest.text());
        programs.push(((bin, text), L1_WRAP_KIND, ProofProfile::L1Wrap));
    }
    for (program, kind, profile) in programs {
        add(kind, MachineType::Reduced, program, None, profile);
    }
    registrations
}

fn register_pipeline_plan(
    backend: &mut dyn ProveBackend,
    registrations: BTreeMap<HandleKey, BinaryRegistration>,
) {
    let mut groups: Vec<Vec<BinaryRegistration>> = Vec::new();
    for (_, registration) in registrations {
        if let Some(group) = groups.iter_mut().find(|group| {
            group[0].bin == registration.bin
                && group[0].text == registration.text
                && group[0].cycles_bound == registration.cycles_bound
        }) {
            group.push(registration);
        } else {
            groups.push(vec![registration]);
        }
    }
    for group in groups {
        let profiles: Vec<Vec<_>> = group
            .iter()
            .map(|r| r.profiles.iter().copied().collect())
            .collect();
        let variants: Vec<_> = group
            .iter()
            .zip(&profiles)
            .map(|(r, p)| {
                (
                    r.kind,
                    r.machine,
                    p.as_slice(),
                    match r.kind {
                        ExecutionKind::Unrolled => "unrolled pipeline program",
                        ExecutionKind::Unified => "unified pipeline program",
                        ExecutionKind::Unified22 => "terminal compression program",
                        ExecutionKind::L1Wrap => "L1 wrap program",
                    },
                )
            })
            .collect();
        backend.register_variants(
            &group[0].bin,
            &group[0].text,
            &variants,
            group[0].cycles_bound,
        );
    }
    backend.finalize_setup();
}

fn advance_standard_stages(
    backend: &mut dyn ProveBackend,
    fsv: &FsvPrograms,
    mut state: RecursionState,
    target: ProofTarget,
    batch_id: u64,
) -> RecursionState {
    if target == ProofTarget::Base {
        return state;
    }

    let unrolled_layers = recursion_unrolled_layers();
    let switch_cycles = unrolled_layers.is_none().then(unified_switch_cycles);

    // === Unrolled recursion layers. ===
    let mut previous_cycles = None;
    let mut layers_proved = 0;
    loop {
        if unrolled_layers == Some(layers_proved) {
            break;
        }
        let program = if state.input_is_base {
            FsvProgram::UnrolledBaseLayer
        } else {
            FsvProgram::UnrolledRecursionLayer
        };
        let guest = fsv.get(program, SetupMachine::UnrolledReduced);
        if let Some(switch_cycles) = switch_cycles {
            let cycles = unrolled_verifier_cost(guest, &state.proof);
            log::debug!(
                "selected verifier cost {cycles} cycles vs switch threshold {switch_cycles}"
            );
            if cycles < switch_cycles {
                break;
            }
            if let Some(previous) = previous_cycles {
                assert!(
                    cycles < previous,
                    "unrolled recursion did not lower the estimated verifier cost \
                     ({previous} -> {cycles} cycles) while at or above the switch threshold \
                     {switch_cycles}"
                );
            }
            previous_cycles = Some(cycles);
        }
        let nd_words = fsv_input(guest, &state.setups, &state.proof);
        let start = Instant::now();
        let (mut new_proof, new_setups) = backend.prove(ProveRequest {
            batch_id,
            bin: guest.bin(),
            text: guest.text(),
            kind: ExecutionKind::Unrolled,
            machine: MachineType::Reduced,
            nd_words,
            profile: ProofProfile::Standard,
        });
        state.timings.unrolled_recursion_ms.push(elapsed_ms(start));
        layers_proved += 1;
        new_proof.set_recursion_chain(&state.chain);

        let end_params = compute_end_params(&new_setups, new_proof.final_pc);
        record_chain_layer(&mut state.chain, SetupMachine::UnrolledReduced, &end_params)
            .unwrap_or_else(|error| panic!("unrolled recursion layer {layers_proved}: {error}"));
        state.chain_end_params.push(end_params);
        state.proof = new_proof;
        state.setups = new_setups;
        state.input_is_base = false;
        log::info!(
            "unrolled recursion layer proved ({} cycles)",
            state.proof.executed_cycles()
        );
    }

    if target == ProofTarget::RecursionUnrolled {
        state.stage = ProofTarget::RecursionUnrolled;
        return state;
    }

    // === Bridge: the unrolled verifier proved in UNIFIED machine mode. ===
    let bridge_program = if state.input_is_base {
        FsvProgram::UnrolledBaseLayer
    } else {
        FsvProgram::UnrolledRecursionLayer
    };
    let bridge = fsv.get(bridge_program, SetupMachine::Unified);
    let nd_words = fsv_input(bridge, &state.setups, &state.proof);
    let start = Instant::now();
    let (mut bridge_proof, bridge_setups) = backend.prove(ProveRequest {
        batch_id,
        bin: bridge.bin(),
        text: bridge.text(),
        kind: ExecutionKind::Unified,
        machine: MachineType::Reduced,
        nd_words,
        profile: ProofProfile::Standard,
    });
    state.timings.unified_recursion_ms.push(elapsed_ms(start));
    bridge_proof.set_recursion_chain(&state.chain);
    let bridge_end_params = compute_end_params(&bridge_setups, bridge_proof.final_pc);
    record_chain_layer(&mut state.chain, SetupMachine::Unified, &bridge_end_params)
        .unwrap_or_else(|error| panic!("bridge layer: {error}"));
    state.chain_end_params.push(bridge_end_params);
    log::info!(
        "bridge proved in unified mode ({} cycles)",
        bridge_proof.executed_cycles()
    );

    // === Final: fsv_unified_recursion_layer in unified mode, repeated until convergence. ===
    let final_mode = BlakeMode::Compression;
    let final_guest = fsv.get(FsvProgram::UnifiedRecursionLayer, SetupMachine::Unified);

    let mut rounds = 0usize;
    let mut previous_shape = None;
    let (mut proof, mut setups) = (bridge_proof, bridge_setups);
    loop {
        let nd_words = fsv_input(final_guest, &setups, &proof);
        let start = Instant::now();
        let (mut new_proof, new_setups) = backend.prove(ProveRequest {
            batch_id,
            bin: final_guest.bin(),
            text: final_guest.text(),
            kind: ExecutionKind::Unified,
            machine: MachineType::Reduced,
            nd_words,
            profile: ProofProfile::Standard,
        });
        state.timings.unified_recursion_ms.push(elapsed_ms(start));
        new_proof.set_recursion_chain(&state.chain);
        let end_params = compute_end_params(&new_setups, new_proof.final_pc);
        record_chain_layer(&mut state.chain, SetupMachine::Unified, &end_params)
            .unwrap_or_else(|error| panic!("unified recursion round {rounds}: {error}"));
        // The history lists repeated rounds of the final program once; the chain counts them.
        if state.chain_end_params.last() != Some(&end_params) {
            state.chain_end_params.push(end_params);
        }
        rounds += 1;
        proof = new_proof;
        setups = new_setups;
        let shape = (
            proof.riscv_proofs.values().map(Vec::len).sum::<usize>(),
            proof
                .delegation_proofs
                .values()
                .map(Vec::len)
                .sum::<usize>(),
        );
        log::debug!(
            "final recursion shape {shape:?}, {} cycles",
            proof.executed_cycles()
        );
        if unified_recursion_has_converged(&proof) {
            break;
        }
        // The first bridge-to-final transition can increase either count.
        if let Some(before) = previous_shape {
            assert!(
                shape < before,
                "final Blake {} round {rounds} did not reduce \
                 (unified chunks, delegation proofs): {before:?} -> {shape:?}",
                final_mode.tag(),
            );
        }
        previous_shape = Some(shape);
    }
    log::info!(
        "unified recursion converged after {rounds} round(s) ({} cycles)",
        proof.executed_cycles()
    );

    state.stage = ProofTarget::RecursionUnified;
    state.proof = proof;
    state.setups = setups;
    state.input_is_base = false;
    state
}

// ==============================================================================
// ProgramProver — the CLI-facing driver
// ==============================================================================

enum BackendImpl {
    Cpu(PipelineBackend<cpu_execution_prover::CpuBackend>),
    #[cfg(feature = "gpu")]
    Gpu(PipelineBackend<gpu_execution_prover::GpuBackend>),
}

impl BackendImpl {
    fn as_dyn(&mut self) -> &mut dyn ProveBackend {
        match self {
            BackendImpl::Cpu(b) => b,
            #[cfg(feature = "gpu")]
            BackendImpl::Gpu(b) => b,
        }
    }
}

/// Standard recursion converges to one unified proof and one Blake delegation proof.
fn unified_recursion_has_converged(proof: &ProgramProof) -> bool {
    let riscv: usize = proof.riscv_proofs.values().map(|v| v.len()).sum();
    let delegation: usize = proof.delegation_proofs.values().map(|v| v.len()).sum();
    riscv == 1 && delegation == 1
}

/// A proving session that uses the program loaded at creation.
pub struct ProgramProver {
    source: ProgramSource,
    program: LoadedProgram,
    exit_pc: u32,
    config: ProgramProverConfig,
    backend: BackendImpl,
    fsv: FsvPrograms,
}

impl ProgramProver {
    pub fn new(source: ProgramSource, config: ProgramProverConfig) -> Result<Self, String> {
        // Resolve source errors before creating the backend's worker pools and buffers.
        let program = load_program(&source)?;
        let exit_pc = setups::program_setups::find_binary_exit_point(&program.bin_u32);
        config.validate()?;
        let fsv = FsvPrograms::load(
            config.target,
            config.soundness_mode,
            config.compression_exit,
        );
        let backend = match config.backend {
            ProverBackend::Cpu => BackendImpl::Cpu(PipelineBackend::new(&config)),
            ProverBackend::Gpu => {
                #[cfg(feature = "gpu")]
                {
                    let mut configuration =
                        PipelineBackend::<gpu_execution_prover::GpuBackend>::configuration(&config);
                    configuration.backend.memory_preset = config.gpu_memory_preset;
                    BackendImpl::Gpu(PipelineBackend::with_configuration(configuration))
                }
                #[cfg(not(feature = "gpu"))]
                {
                    return Err(
                        "CLI was compiled without `gpu` feature, but `--backend gpu` was requested"
                            .to_string(),
                    );
                }
            }
        };
        let mut prover = Self {
            source,
            program,
            exit_pc,
            fsv,
            config,
            backend,
        };
        prover.register_pipeline_binaries();
        Ok(prover)
    }

    /// Register the complete pipeline from the user program through the target.
    fn register_pipeline_binaries(&mut self) {
        let started = Instant::now();
        let cycles_bound = self.config.cycles_bound;
        let registrations = pipeline_registrations(
            &self.program,
            self.config.target,
            self.config.soundness_mode,
            cycles_bound,
            &self.fsv,
        );
        let count = registrations.len();
        register_pipeline_plan(self.backend.as_dyn(), registrations);
        log::info!(
            "prepared {count} pipeline binaries in {} ms",
            elapsed_ms(started)
        );
    }

    /// Verifies a proof made by this prover. The trusted end params come from the setups
    /// this prover computed for its program and the fsv programs, so nothing is recomputed;
    /// `verify_artifact_in_mode` verifies without trusting this prover.
    pub fn verify(&mut self, artifact: &ProofArtifact) -> Result<[u32; 16], String> {
        artifact.validate_expected_mode(self.config.soundness_mode)?;
        if artifact.target != self.config.target {
            validate_continuation_request(artifact, self.config.target)?;
        }
        // the guests of this session are loaded for its own exit
        if artifact.target >= ProofTarget::Compression
            && artifact.compression_exit != self.config.compression_exit
        {
            return Err(format!(
                "artifact compression exit {:?} does not match the session's {:?}",
                artifact.compression_exit, self.config.compression_exit
            ));
        }
        validate_artifact_envelope(artifact)?;
        validate_program_security_level(artifact)?;
        validate_program_hashes(&self.program, &self.source, artifact)?;
        validate_artifact_chain(artifact)?;
        let loaded = &self.program;
        let fsv = &self.fsv;
        let backend = self.backend.as_dyn();
        let mut final_setups = None;
        let expected = expected_chain_end_params(
            artifact.target,
            artifact.soundness_mode,
            artifact.chain_end_params.len(),
            BlakeMode::Compression.tag(),
            BlakeMode::Compression.tag(),
            BlakeMode::Compression.tag(),
            artifact.compression_exit,
            &mut |program| {
                let (kind, machine, profile, (bin, text, exit_pc)) = match program {
                    ChainProgram::User => (
                        ExecutionKind::Unrolled,
                        MachineType::FullUnsigned,
                        ProofProfile::Standard,
                        (
                            loaded.bin_u32.as_slice(),
                            loaded.text_u32.as_slice(),
                            self.exit_pc,
                        ),
                    ),
                    ChainProgram::Fsv(program, fsv_profile, _, _, setup_machine) => {
                        let words = fsv.words_with_exit_pc(program, fsv_profile, setup_machine);
                        let (kind, profile) = match setup_machine {
                            SetupMachine::Unified => {
                                (ExecutionKind::Unified, ProofProfile::Standard)
                            }
                            SetupMachine::Compression(profile) => {
                                let spec = compression_stage(CompressionRole::Recurrent, profile);
                                (spec.kind, spec.profile)
                            }
                            _ => (ExecutionKind::Unrolled, ProofProfile::Standard),
                        };
                        (kind, MachineType::Reduced, profile, words)
                    }
                };
                let setups = backend.setups(kind, machine, bin, text, profile);
                let end_params = compute_end_params(&setups, exit_pc);
                final_setups = Some(setups);
                Ok(end_params)
            },
        )?;
        verify_against_chain(
            artifact,
            &expected,
            self.config.soundness_mode,
            final_setups.as_ref(),
        )
    }

    /// Prove `input_words` from the base layer to the configured target.
    pub fn prove_words(
        &mut self,
        batch_id: u64,
        input_words: Vec<u32>,
    ) -> Result<ProofArtifact, String> {
        // Base layer: the user program, unrolled, full-unsigned ISA.
        let start = Instant::now();
        let (proof, setups) = self.backend.as_dyn().prove(ProveRequest {
            batch_id,
            bin: &self.program.bin_u32,
            text: &self.program.text_u32,
            kind: ExecutionKind::Unrolled,
            machine: MachineType::FullUnsigned,
            nd_words: input_words,
            profile: ProofProfile::Standard,
        });
        let base_ms = elapsed_ms(start);
        let program_cycles = proof.executed_cycles();
        validate_base_exit_pc(
            self.exit_pc,
            proof.final_pc,
            program_cycles,
            self.config.cycles_bound,
        )?;
        log::info!("base layer proved ({program_cycles} cycles)");

        let base_end_params = compute_end_params(&setups, proof.final_pc);
        let state = RecursionState {
            stage: ProofTarget::Base,
            l1: None,
            proof,
            setups,
            chain_end_params: vec![base_end_params],
            chain: FsvRecursionChain::begin(&base_end_params),
            input_is_base: true,
            timings: ProofTimingsMs {
                total_ms: 0,
                base_ms,
                unrolled_recursion_ms: Vec::new(),
                unified_recursion_ms: Vec::new(),
                compression_ms: Vec::new(),
                l1_wrap_ms: None,
            },
            program_cycles,
        };

        let state = advance_to_target(
            self.backend.as_dyn(),
            &self.fsv,
            state,
            self.config.target,
            self.config.soundness_mode,
            batch_id,
        );

        Ok(finalize_artifact(
            &self.config,
            batch_id,
            &self.program,
            state,
        ))
    }

    /// Verify and continue an artifact using this session's registered pipeline.
    pub fn continue_artifact(&mut self, artifact: ProofArtifact) -> Result<ProofArtifact, String> {
        validate_continuation_request(&artifact, self.config.target)?;
        self.verify(&artifact)?;

        let batch_id = artifact.batch_id;
        // A single chain entry (just the base end-params) means no recursion
        // layer ran — the stored proof is a base-layer proof even if the
        // artifact target is RecursionUnrolled.
        let input_is_base = artifact.chain_end_params.len() <= 1;
        let state = RecursionState {
            stage: artifact.target,
            l1: artifact.l1,
            proof: artifact.proof,
            setups: artifact.setups,
            chain_end_params: artifact.chain_end_params,
            chain: artifact.chain,
            input_is_base,
            timings: artifact.timings_ms,
            program_cycles: artifact.program_cycles,
        };

        let state = advance_to_target(
            self.backend.as_dyn(),
            &self.fsv,
            state,
            self.config.target,
            self.config.soundness_mode,
            batch_id,
        );

        Ok(finalize_artifact(
            &self.config,
            batch_id,
            &self.program,
            state,
        ))
    }
}

fn finalize_artifact(
    config: &ProgramProverConfig,
    batch_id: u64,
    loaded: &LoadedProgram,
    mut state: RecursionState,
) -> ProofArtifact {
    state.timings.total_ms = state.timings.base_ms
        + state.timings.unrolled_recursion_ms.iter().sum::<u64>()
        + state.timings.unified_recursion_ms.iter().sum::<u64>()
        + state.timings.compression_ms.iter().sum::<u64>()
        + state.timings.l1_wrap_ms.unwrap_or(0);
    log::info!(
        "proving stages took {} ms (base {} ms, unrolled {:?} ms, unified {:?} ms, compression {:?} ms, wrap {:?} ms)",
        state.timings.total_ms,
        state.timings.base_ms,
        state.timings.unrolled_recursion_ms,
        state.timings.unified_recursion_ms,
        state.timings.compression_ms,
        state.timings.l1_wrap_ms
    );

    ProofArtifact {
        schema_version: ARTIFACT_SCHEMA_VERSION,
        security_level: COMPILED_SECURITY_LEVEL,
        soundness_mode: config.soundness_mode,
        target: config.target,
        batch_id,
        cycles: state.proof.executed_cycles(),
        program_cycles: state.program_cycles,
        program_bin_keccak: loaded.bin_keccak,
        program_text_keccak: loaded.text_keccak,
        timings_ms: state.timings,
        proof_counts: ProofCounts::from_proof(&state.proof),
        chain_end_params: state.chain_end_params,
        chain: state.chain,
        // Keep the fixed stage-mode tags in the artifact schema.
        blake_unrolled: BlakeMode::Compression.tag().to_string(),
        blake_bridge: BlakeMode::Compression.tag().to_string(),
        blake_final: BlakeMode::Compression.tag().to_string(),
        compression_exit: config.compression_exit,
        l1: state.l1,
        proof: state.proof,
        setups: state.setups,
    }
}

// ==============================================================================
// Verification
// ==============================================================================

/// Trusted unified chain hashes, under a caller-selected standard soundness mode, for zero, one,
/// or at least two unrolled recursion layers: the hashes of [`recursion_paths_in_mode`] for
/// [`ProofTarget::RecursionUnified`].
///
/// They do not depend on the compression exit: the unified chain ends before compression, and
/// the compression proofs of either exit continue the same unified proofs.
pub fn unified_verification_chain_hashes_in_mode(
    source: &ProgramSource,
    mode: SoundnessMode,
) -> Result<[[u32; 8]; 3], String> {
    three_chain_hashes(recursion_paths_in_mode(
        source,
        mode,
        ProofTarget::RecursionUnified,
        FsvExit::Plain,
    )?)
}

/// The chain hashes an L1 verifier pins for a program, under a caller-selected standard soundness
/// mode, for proofs whose base run took zero, one, or at least two unrolled recursion layers: the
/// hashes of [`recursion_paths_in_mode`] for [`ProofTarget::L1`].
///
/// Each is the chain an L1 proof reports: the wrap verifies the last compression proof and
/// outputs its chain, unextended, in registers x18..x25. The EVM verifier returns those registers
/// as `auxInput`, [`chain_hash_bytes32`].
///
/// `compression_exit` is the exit of the repeatable compression guest that proved the chain,
/// [`ProgramProverConfig::compression_exit`]. The two exits are different programs, so they
/// have different hashes; an L1 verifier pins those of the proofs it accepts.
pub fn l1_verification_chain_hashes_in_mode(
    source: &ProgramSource,
    mode: SoundnessMode,
    compression_exit: FsvExit,
) -> Result<[[u32; 8]; 3], String> {
    three_chain_hashes(recursion_paths_in_mode(
        source,
        mode,
        ProofTarget::L1,
        compression_exit,
    )?)
}

fn three_chain_hashes(paths: Vec<RecursionPath>) -> Result<[[u32; 8]; 3], String> {
    let hashes: Vec<[u32; 8]> = paths.iter().map(RecursionPath::chain_hash).collect();
    hashes
        .try_into()
        .map_err(|hashes: Vec<_>| format!("expected 3 recursion paths, found {}", hashes.len()))
}

/// A chain hash as a bytes32: the eight words, each little-endian, in order. This is how the
/// EVM verifier returns the chain of an L1 proof (registers x18..x25) as `auxInput`.
pub fn chain_hash_bytes32(hash: &[u32; 8]) -> [u8; 32] {
    let mut bytes = [0; 32];
    for (i, word) in hash.iter().enumerate() {
        bytes[4 * i..4 * i + 4].copy_from_slice(&word.to_le_bytes());
    }
    bytes
}

/// The proofs of a program whose recursion chains have one hash: the base runs that took
/// `unrolled_layers` unrolled recursion layers.
///
/// The hash of a chain commits to the base program and to the program at every position that
/// the chain records (`full_statement_verifier::recursion_chain`), not to the number of proofs at
/// a position. Of the positions, the unrolled layers decide whether `[0]` (one or more) and `[1]`
/// (two or more) are recorded, and with that which program is at `[2]`; every other position is
/// recorded by every chain of the mode. So a program has three paths per target and mode: zero,
/// one, and two or more unrolled layers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursionPath {
    /// The unrolled recursion layers of the base runs on this path, up to the most that the L1
    /// verifier of the mode accepts (`MAX_RECURSION_LAYERS_ON_L1`, with one unified recursion
    /// round).
    pub unrolled_layers: std::ops::RangeInclusive<usize>,
    /// The chain of the first of these runs, with one unified recursion round.
    pub chain: FsvRecursionChain,
}

impl RecursionPath {
    pub fn chain_hash(&self) -> [u32; 8] {
        self.chain.record().0
    }
}

/// The recursion paths of a program's `target` proofs (`RecursionUnified`, `Compression` or
/// `L1`) under a standard soundness mode, derived from the program and the checked-in fsv
/// binaries without proving: one per distinct chain hash, by unrolled recursion layers.
///
/// For every number of unrolled recursion layers, from none until the L1 verifier of the mode
/// rejects the chain, it walks the chain that the pipeline produces up to the L1 wrap
/// (`expected_chain_end_params`, then `RecursionChain::try_advance` as the verifiers do), and
/// requires it to end in a state that the L1 verifier accepts (`check_chain_state_on_l1`,
/// `ChainMilestones::permitted_on_l1`). The chain of a `target` proof is the start of that walk:
/// up to the final unified-layer proof for `RecursionUnified`, the whole of it for `Compression`
/// and `L1`, as the wrap reports the chain of the last compression proof unextended.
///
/// `compression_exit` is the exit of the repeatable compression guest,
/// [`ProgramProverConfig::compression_exit`]. A `RecursionUnified` chain has no compression
/// guest, so it takes [`FsvExit::Plain`] only; the masking exit needs a mode that has such a
/// guest. Either mismatch is an error.
pub fn recursion_paths_in_mode(
    source: &ProgramSource,
    mode: SoundnessMode,
    target: ProofTarget,
    compression_exit: FsvExit,
) -> Result<Vec<RecursionPath>, String> {
    if target < ProofTarget::RecursionUnified {
        return Err(format!("{target:?} proofs carry no final chain"));
    }
    let loaded = load_program(source)?;
    let worker = worker::Worker::new();
    let mut end_params = recomputed_end_params(&loaded, &worker, mode);
    recursion_paths(mode, target, compression_exit, &mut end_params)
}

fn recursion_paths(
    mode: SoundnessMode,
    target: ProofTarget,
    compression_exit: FsvExit,
    end_params: &mut dyn FnMut(ChainProgram) -> Result<[u32; 8], String>,
) -> Result<Vec<RecursionPath>, String> {
    // The walk below always goes up to the L1 wrap, so `expected_chain_end_params` sees the L1
    // target; the exit of a chain that ends before compression is refused here.
    if target < ProofTarget::Compression && !compression_exit.is_plain() {
        return Err(format!(
            "a {target:?} chain has no compression guest to exit with {compression_exit:?}"
        ));
    }
    let tag = BlakeMode::Compression.tag();
    let mut paths: Vec<RecursionPath> = Vec::new();
    // Every unrolled layer is a recursion layer of the chain: the L1 bound ends the walk.
    for unrolled_layers in 0..=MAX_RECURSION_LAYERS_ON_L1 as usize {
        let n = fixed_chain_layers(ProofTarget::L1, mode) + unrolled_layers;
        let layers = expected_chain_end_params(
            ProofTarget::L1,
            mode,
            n,
            tag,
            tag,
            tag,
            compression_exit,
            end_params,
        )?;
        let (_, l1_state) = rebuild_chain(&layers)?.record();
        match check_chain_state_on_l1(mode, &l1_state) {
            Ok(_) => {}
            Err(L1ChainStateError::TooManyRecursionLayers) if !paths.is_empty() => return Ok(paths),
            Err(error) => {
                return Err(format!(
                    "the L1 verifier rejects the chain with {unrolled_layers} unrolled recursion layers: {error:?}"
                ))
            }
        }

        let chain = rebuild_chain(&layers[..fixed_chain_layers(target, mode) + unrolled_layers])?;
        let hash = chain.record().0;
        match paths.iter().position(|path| path.chain_hash() == hash) {
            Some(last) if last + 1 == paths.len() => {
                let path = &mut paths[last];
                path.unrolled_layers = *path.unrolled_layers.start()..=unrolled_layers;
            }
            Some(_) => {
                return Err(format!(
                    "the chain with {unrolled_layers} unrolled recursion layers repeats an earlier path"
                ))
            }
            None => paths.push(RecursionPath {
                unrolled_layers: unrolled_layers..=unrolled_layers,
                chain,
            }),
        }
    }
    Err(format!(
        "the L1 verifier accepts more than {MAX_RECURSION_LAYERS_ON_L1} recursion layers"
    ))
}

/// Complete caller-trusted verification records for one program and mode.
/// Like the binary itself, this file is a trusted input.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TrustedParams {
    schema_version: u32,
    program_hash: [u8; 32],
    soundness_mode: SoundnessMode,
    programs: Vec<TrustedProgramParams>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct TrustedProgramParams {
    program_hash: [u8; 32],
    machine: SetupMachine,
    setups: Setups,
    exit_pc: u32,
    end_params: [u32; 8],
}

fn compute_trusted_program_params(
    bin: &[u32],
    text: &[u32],
    machine: SetupMachine,
    mode: SoundnessMode,
    worker: &worker::Worker,
    commit: &mut setups::program_setups::SetupCommitter<'_>,
) -> Result<TrustedProgramParams, String> {
    let start = Instant::now();
    let setups = recompute_program_setups_with_committer(bin, text, machine, mode, worker, commit);
    let exit_pc = find_binary_exit_point(bin)?;
    let end_params = compute_end_params(&setups, exit_pc);
    log::info!(
        "computed trusted {machine:?} params in {} ms",
        elapsed_ms(start)
    );
    Ok(TrustedProgramParams {
        program_hash: fsv_digest(bin, text).0,
        machine,
        setups,
        exit_pc,
        end_params,
    })
}

/// Compute trusted records from the user program through `target`, excluding the L1 wrap.
/// `compression_exit` selects the compression guest that gets a record, as
/// [`ProgramProverConfig::compression_exit`] does for proving.
pub fn compute_trusted_params(
    source: &ProgramSource,
    soundness_mode: SoundnessMode,
    target: ProofTarget,
    backend: ProverBackend,
    compression_exit: FsvExit,
) -> Result<TrustedParams, String> {
    let loaded = load_program(source)?;
    let worker = worker::Worker::new();
    let target = target.min(ProofTarget::Compression);
    if !compression_exit.is_plain() {
        if target < ProofTarget::Compression {
            return Err(format!(
                "the {compression_exit:?} compression exit needs a target with compression"
            ));
        }
        validate_compression_exit(soundness_mode, compression_exit)?;
    }
    let fsv = FsvPrograms::load(target, soundness_mode, compression_exit);
    #[cfg(feature = "gpu")]
    let mut gpu = (backend == ProverBackend::Gpu)
        .then(gpu_execution_prover::baby_bear::trusted_params::TrustedSetupCommitter::new);
    #[cfg(not(feature = "gpu"))]
    if backend == ProverBackend::Gpu {
        return Err("GPU trusted params require the `gpu` feature".into());
    }
    let mut programs = Vec::new();
    for (_, registration) in pipeline_registrations(&loaded, target, soundness_mode, None, &fsv) {
        for profile in registration.profiles {
            let machine = match (registration.kind, registration.machine, profile) {
                (ExecutionKind::Unrolled, MachineType::FullUnsigned, ProofProfile::Standard) => {
                    SetupMachine::UnrolledFullUnsigned
                }
                (ExecutionKind::Unrolled, MachineType::Reduced, ProofProfile::Standard) => {
                    SetupMachine::UnrolledReduced
                }
                (ExecutionKind::Unified, _, ProofProfile::Standard) => SetupMachine::Unified,
                (ExecutionKind::Unified, _, ProofProfile::Compression) => {
                    SetupMachine::Compression(CompressionProfile::Step)
                }
                (ExecutionKind::Unified22, _, ProofProfile::CompressionFinal) => {
                    SetupMachine::Compression(CompressionProfile::Final)
                }
                other => unreachable!("unsupported trusted params registration {other:?}"),
            };
            #[cfg(feature = "gpu")]
            let record = if let Some(gpu) = gpu.as_mut() {
                gpu.reset_peak();
                let record = compute_trusted_program_params(
                    &registration.bin,
                    &registration.text,
                    machine,
                    soundness_mode,
                    &worker,
                    &mut |config, setup| gpu.commit(config, setup),
                )?;
                log::info!(
                    "trusted {machine:?} record peak device allocation: {} bytes",
                    gpu.peak()
                );
                record
            } else {
                compute_trusted_program_params(
                    &registration.bin,
                    &registration.text,
                    machine,
                    soundness_mode,
                    &worker,
                    &mut setups::program_setups::cpu_setup_committer(&worker),
                )?
            };
            #[cfg(not(feature = "gpu"))]
            let record = compute_trusted_program_params(
                &registration.bin,
                &registration.text,
                machine,
                soundness_mode,
                &worker,
                &mut setups::program_setups::cpu_setup_committer(&worker),
            )?;
            programs.push(record);
        }
    }
    Ok(TrustedParams {
        schema_version: 1,
        program_hash: fsv_digest(&loaded.bin_u32, &loaded.text_u32).0,
        soundness_mode,
        programs,
    })
}

impl TrustedParams {
    fn validate(&self, loaded: &LoadedProgram, expected_mode: SoundnessMode) {
        assert_eq!(self.schema_version, 1, "unsupported trusted params schema");
        assert_eq!(
            self.program_hash,
            fsv_digest(&loaded.bin_u32, &loaded.text_u32).0,
            "trusted params program hash does not match the supplied program"
        );
        assert_eq!(
            self.soundness_mode, expected_mode,
            "trusted params soundness mode does not match the requested mode"
        );
    }

    fn resolve(&self, program: ChainProgram) -> &TrustedProgramParams {
        let (hash, machine) = match program {
            ChainProgram::User => (self.program_hash, SetupMachine::UnrolledFullUnsigned),
            ChainProgram::Fsv(program, profile, blake, exit, machine) => {
                let guest = load_fsv(&FsvDescriptor {
                    profile,
                    exit,
                    ..FsvDescriptor::new(self.soundness_mode, program, blake)
                });
                (fsv_digest(guest.bin(), guest.text()).0, machine)
            }
        };
        let mut entries = self
            .programs
            .iter()
            .filter(|record| record.machine == machine && record.program_hash == hash);
        let record = entries
            .next()
            .expect("trusted params have no record for this program hash and machine");
        assert!(entries.next().is_none(), "duplicate trusted program params");
        record
    }
}

/// Verify with a caller-supplied acceptance mode, before loading the source or setups.
pub fn verify_artifact_in_mode(
    artifact: &ProofArtifact,
    source: &ProgramSource,
    expected_mode: SoundnessMode,
) -> Result<[u32; 16], String> {
    verify_artifact_with_trusted_params_in_mode(artifact, source, expected_mode, None)
}

/// Verify using an optional caller-trusted parameter file. Without it, derive
/// the trusted parameters from the supplied binary and checked-in FSVs.
pub fn verify_artifact_with_trusted_params_in_mode(
    artifact: &ProofArtifact,
    source: &ProgramSource,
    expected_mode: SoundnessMode,
    trusted: Option<&TrustedParams>,
) -> Result<[u32; 16], String> {
    artifact.validate_expected_mode(expected_mode)?;
    validate_artifact_envelope(artifact)?;
    let loaded = load_and_validate_program(source, artifact)?;
    verify_accepted_artifact(artifact, &loaded, expected_mode, trusted)
}

/// [`verify_artifact_in_mode`] after the acceptance check, with the artifact's program already
/// loaded and checked against it.
fn verify_accepted_artifact(
    artifact: &ProofArtifact,
    loaded: &LoadedProgram,
    expected_mode: SoundnessMode,
    trusted: Option<&TrustedParams>,
) -> Result<[u32; 16], String> {
    validate_artifact_chain(artifact)?;

    // Trusted per-layer end-params, recomputed from the supplied program and
    // the checked-in fsv binaries (see the program-binding module comment
    // below). Cross-check the artifact's claimed history entry by entry
    // (stronger than internal consistency), then bind the verifier's
    // authenticated output chain to the trusted chain.
    let worker = trusted.is_none().then(worker::Worker::new);
    if let Some(trusted) = trusted {
        trusted.validate(loaded, expected_mode);
    }
    let mut recompute = worker
        .as_ref()
        .map(|worker| recomputed_end_params(loaded, worker, expected_mode));
    let mut trusted_setups = None;
    let expected = expected_chain_end_params(
        artifact.target,
        artifact.soundness_mode,
        artifact.chain_end_params.len(),
        &artifact.blake_unrolled,
        &artifact.blake_bridge,
        &artifact.blake_final,
        artifact.compression_exit,
        &mut |program| match trusted {
            Some(trusted) => {
                let record = trusted.resolve(program);
                trusted_setups = Some(&record.setups);
                Ok(record.end_params)
            }
            None => recompute.as_mut().unwrap()(program),
        },
    )?;
    verify_against_chain(artifact, &expected, expected_mode, trusted_setups)
}

fn verify_against_chain(
    artifact: &ProofArtifact,
    expected: &[ChainLayer],
    expected_mode: SoundnessMode,
    trusted_setups: Option<&Setups>,
) -> Result<[u32; 16], String> {
    if layers_end_params(expected) != artifact.chain_end_params {
        return Err(
            "artifact chain_end_params do not match the trusted per-layer end-params".to_string(),
        );
    }
    if let Some(trusted_setups) = trusted_setups {
        assert_eq!(
            &artifact.setups, trusted_setups,
            "artifact final-layer setups do not match trusted params"
        );
    }
    let expected_chain = rebuild_chain(expected)?;
    if artifact.chain.end_params() != expected_chain.end_params() {
        return Err("artifact chain does not match the trusted per-layer end-params".to_string());
    }

    // The claim shape decides the statement flavor: a single layer is a
    // base-layer statement (no recursion chain in the stream).
    let is_base = expected.len() == 1;
    let (output, chain_state) = match artifact.target {
        ProofTarget::Base | ProofTarget::RecursionUnrolled => native_verify_unrolled_in_mode(
            build_unrolled_stream(
                &artifact.setups,
                &artifact.proof,
                verifier_common::BLAKE_MODE,
            ),
            is_base,
            expected_mode,
        ),
        ProofTarget::RecursionUnified => native_verify_unified_in_mode(
            build_unified_stream(
                &artifact.setups,
                &artifact.proof,
                verifier_common::BLAKE_MODE,
            ),
            is_base,
            expected_mode,
        ),
        ProofTarget::Compression | ProofTarget::L1 => native_verify_unified_compression_in_mode(
            build_unified_stream(
                &artifact.setups,
                &artifact.proof,
                verifier_common::BLAKE_MODE,
            ),
            expected_mode,
        ),
    }
    .map_err(|error| format!("NativeVerificationFailed: {error}"))?;
    let (expected_digest, expected_state) = expected_chain.record();
    ensure_recursion_chain_binds_program(&output, &expected_digest)?;
    ensure_recursion_chain_state(&artifact.chain, expected_state, chain_state)?;
    Ok(output)
}

fn ensure_recursion_chain_state(
    artifact_chain: &FsvRecursionChain,
    mut expected_state: [u32; RECURSION_CHAIN_REGISTER_WORDS],
    chain_state: [u32; RECURSION_CHAIN_REGISTER_WORDS],
) -> Result<(), String> {
    if chain_state != artifact_chain.record().1 {
        return Err(
            "recursion chain state proven by the proof does not match the artifact chain"
                .to_string(),
        );
    }
    let unified_rounds = &mut expected_state[1];
    if *unified_rounds != 0 {
        *unified_rounds = chain_state[1].max(*unified_rounds);
    }
    if chain_state != expected_state {
        return Err(format!(
            "RecursionChainHistoryMismatch: proven state {chain_state:?} does not match the artifact history {expected_state:?}"
        ));
    }
    Ok(())
}

// ==============================================================================
// Program binding
// ==============================================================================
//
// The artifact JSON (program_*_keccak, chain_end_params, chain_hash, setups,
// blake tags, ...) is attacker-editable, and the recursion verifier's setup
// is the program-independent embedded verifier — so neither constrains which
// base program a recursion proof actually attests to. The authenticated value
// is the verifier's returned `output[8..16]`: the recursion chain the STARK
// proved. We therefore recompute the EXPECTED chain exclusively from trusted
// inputs — the supplied `--bin`/`--text` and the checked-in
// `tools/gkr_verifier` fsv binaries — and reject unless it matches
// `output[8..16]`. The artifact's chain_end_params / blake tags are only a
// CLAIM of the pipeline shape: they select among trusted binaries and trusted
// derivations, so lying about them makes the comparison fail.

/// Statically derive the program's exit PC: the loop that ends the exit tail
/// (`riscv_common::EXIT_TAIL_SEQUENCE`), which base programs and recursion
/// guests share since every exit function of `riscv_common` ends with it.
/// Thin fallible wrapper over `setups::program_setups::find_binary_exit_point`,
/// which panics on a binary without exactly one such tail.
fn find_binary_exit_point(binary: &[u32]) -> Result<u32, String> {
    std::panic::catch_unwind(|| setups::program_setups::find_binary_exit_point(binary))
        .map_err(|_| "binary has no unique exit sequence".to_string())
}

fn validate_base_exit_pc(
    exit_pc: u32,
    final_pc: u32,
    program_cycles: u64,
    cycles_bound: Option<u32>,
) -> Result<(), String> {
    if final_pc != exit_pc {
        return Err(format!(
            "base run ended at PC {final_pc:#x} after {program_cycles} cycles (cycle bound {cycles_bound:?}), expected exit PC {exit_pc:#x}"
        ));
    }
    Ok(())
}

/// Which setup family a layer's program is proven under.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
enum SetupMachine {
    /// Unrolled machine, full-unsigned ISA (base user programs).
    UnrolledFullUnsigned,
    /// Unrolled machine, reduced ISA (fsv unrolled verifier layers).
    UnrolledReduced,
    /// Unified reduced machine (bridge + final layers).
    Unified,
    Compression(CompressionProfile),
}

impl SetupMachine {
    /// Kind of the proofs made on this machine, as the statement that verifies them names it
    /// to the recursion chain: the unrolled statement, the unified one with delegation proofs,
    /// and the two zero-delegation compression ones. A base program is not recorded, it starts
    /// the chain.
    const fn verified_proof(self) -> Option<VerifiedProof> {
        match self {
            SetupMachine::UnrolledFullUnsigned => None,
            SetupMachine::UnrolledReduced => Some(VerifiedProof::Unrolled),
            SetupMachine::Unified => Some(VerifiedProof::UnifiedWithDelegation),
            SetupMachine::Compression(CompressionProfile::Step) => {
                Some(VerifiedProof::UnifiedWithoutDelegation)
            }
            SetupMachine::Compression(CompressionProfile::Final) => {
                Some(VerifiedProof::UnifiedWithoutDelegationFinalStep)
            }
        }
    }
}

/// Recompute the per-program `Setups` map for `(binary, machine)` WITHOUT
/// proving, byte-identical to what the provers produce (see
/// `setups::program_setups`).
fn recompute_program_setups(
    bin: &[u32],
    text: &[u32],
    machine: SetupMachine,
    soundness_mode: prover::definitions::SoundnessMode,
    worker: &worker::Worker,
) -> Setups {
    recompute_program_setups_with_committer(
        bin,
        text,
        machine,
        soundness_mode,
        worker,
        &mut setups::program_setups::cpu_setup_committer(worker),
    )
}

fn recompute_program_setups_with_committer(
    bin: &[u32],
    text: &[u32],
    machine: SetupMachine,
    soundness_mode: SoundnessMode,
    worker: &worker::Worker,
    commit: &mut setups::program_setups::SetupCommitter<'_>,
) -> Setups {
    use riscv_transpiler::cycle::IMStandardIsaConfigUnsignedMulDivOnly as FullUnsignedConfig;
    use riscv_transpiler::cycle::ReducedMachineWithDelegation as ReducedConfig;
    use setups::program_setups::{
        compute_unified_program_setups_in_mode, compute_unrolled_program_setups_in_mode,
    };

    let mut padded_bin = bin.to_vec();
    let mut padded_text = text.to_vec();
    setups::pad_bytecode_for_proving(&mut padded_bin);
    setups::pad_bytecode_for_proving(&mut padded_text);

    let use_caches = true;
    let security_level = COMPILED_SECURITY_LEVEL.to_prover();
    match machine {
        SetupMachine::UnrolledFullUnsigned => {
            compute_unrolled_program_setups_in_mode::<FullUnsignedConfig, Global>(
                &padded_bin,
                &padded_text,
                use_caches,
                security_level,
                soundness_mode,
                worker,
                commit,
            )
        }
        SetupMachine::UnrolledReduced => {
            compute_unrolled_program_setups_in_mode::<ReducedConfig, Global>(
                &padded_bin,
                &padded_text,
                use_caches,
                security_level,
                soundness_mode,
                worker,
                commit,
            )
        }
        SetupMachine::Compression(profile) => {
            setups::program_setups::compute_unified_program_setups_for_profile::<Global>(
                &padded_bin,
                &padded_text,
                use_caches,
                security_level,
                profile.proof_profile(),
                soundness_mode,
                worker,
                commit,
            )
        }
        SetupMachine::Unified => compute_unified_program_setups_in_mode::<Global>(
            &padded_bin,
            &padded_text,
            use_caches,
            security_level,
            soundness_mode,
            worker,
            commit,
        ),
    }
}

/// Keep mode identity even when current base caps coincide across modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct TrustedEndParamsKey {
    machine: SetupMachine,
    soundness_mode: prover::definitions::SoundnessMode,
    program_hash: [u8; 32],
}

/// Trusted standard end params keyed by machine, soundness mode and exact binary/text identity.
fn trusted_end_params_cache(
) -> &'static std::sync::Mutex<std::collections::HashMap<TrustedEndParamsKey, [u32; 8]>> {
    static CACHE: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<TrustedEndParamsKey, [u32; 8]>>,
    > = std::sync::OnceLock::new();
    CACHE.get_or_init(Default::default)
}

fn trusted_end_params_key(
    machine: SetupMachine,
    bin: &[u32],
    text: &[u32],
    soundness_mode: prover::definitions::SoundnessMode,
) -> TrustedEndParamsKey {
    TrustedEndParamsKey {
        machine,
        soundness_mode,
        program_hash: fsv_digest(bin, text).0,
    }
}

/// Mode-explicit standard setup reconstruction. Special-profile setups need their own producer.
fn trusted_end_params_in_mode(
    bin: &[u32],
    text: &[u32],
    machine: SetupMachine,
    soundness_mode: prover::definitions::SoundnessMode,
    worker: &worker::Worker,
) -> Result<[u32; 8], String> {
    let key = trusted_end_params_key(machine, bin, text, soundness_mode);
    let cache = trusted_end_params_cache();
    if let Some(end_params) = cache.lock().unwrap().get(&key) {
        return Ok(*end_params);
    }

    let start = Instant::now();
    let setups = recompute_program_setups(bin, text, machine, soundness_mode, worker);
    let exit_pc = find_binary_exit_point(bin)?;
    let end_params = compute_end_params(&setups, exit_pc);
    log::info!("recomputed {machine:?} setups in {} ms", elapsed_ms(start));
    cache.lock().unwrap().insert(key, end_params);
    Ok(end_params)
}

/// Read a fixed stage-mode tag from an untrusted artifact.
fn parse_blake_tag(tag: &str) -> Result<BlakeMode, String> {
    if tag != BlakeMode::Compression.tag() {
        return Err(format!(
            "artifact Blake mode {tag:?} does not match the fixed pipeline mode"
        ));
    }
    Ok(BlakeMode::Compression)
}

/// The unrolled prefix excludes the fixed Standard and compression tails.
fn claimed_unrolled_layers(
    target: ProofTarget,
    mode: SoundnessMode,
    n: usize,
) -> Result<usize, String> {
    if target == ProofTarget::Base && n != 1 {
        return Err(format!("Base artifact must claim exactly 1 layer, got {n}"));
    }
    let tail = fixed_chain_layers(target, mode);
    n.checked_sub(tail)
        .ok_or_else(|| format!("{target:?} artifact must claim at least {tail} layers, got {n}"))
}

/// The chain entries of a `target` artifact other than its unrolled recursion layers: the user
/// program, then the bridge and final unified layers and the compression schedule, as reached.
fn fixed_chain_layers(target: ProofTarget, mode: SoundnessMode) -> usize {
    match target {
        ProofTarget::Base | ProofTarget::RecursionUnrolled => 1,
        ProofTarget::RecursionUnified => 3,
        // The L1 wrap reports the compression chain without extending it.
        ProofTarget::Compression | ProofTarget::L1 => 3 + compression_schedule(mode).len(),
    }
}

fn chain_unrolled_layers(artifact: &ProofArtifact) -> Result<usize, String> {
    claimed_unrolled_layers(
        artifact.target,
        artifact.soundness_mode,
        artifact.chain_end_params.len(),
    )
}

enum ChainProgram {
    User,
    Fsv(FsvProgram, FsvProfile, BlakeMode, FsvExit, SetupMachine),
}

/// End params recomputed from the supplied program and the checked-in fsv binaries.
fn recomputed_end_params<'a>(
    loaded: &'a LoadedProgram,
    worker: &'a worker::Worker,
    soundness_mode: prover::definitions::SoundnessMode,
) -> impl FnMut(ChainProgram) -> Result<[u32; 8], String> + 'a {
    move |program| match program {
        ChainProgram::User => trusted_end_params_in_mode(
            &loaded.bin_u32,
            &loaded.text_u32,
            SetupMachine::UnrolledFullUnsigned,
            soundness_mode,
            worker,
        ),
        ChainProgram::Fsv(program, profile, blake, exit, setup_machine) => {
            let descriptor = FsvDescriptor {
                profile,
                exit,
                ..FsvDescriptor::new(soundness_mode, program, blake)
            };
            let guest = load_fsv(&descriptor);
            trusted_end_params_in_mode(
                guest.bin(),
                guest.text(),
                setup_machine,
                soundness_mode,
                worker,
            )
        }
    }
}

/// Reconstruct the pipeline's per-layer `end_params` from trusted inputs only, which
/// `end_params` supplies per chain program. The artifact contributes only the CLAIM shape:
/// target, number of chain entries, blake tags, and the exit of the compression guest. The
/// claims only select among the built guests, so a lie makes the chain comparison fail.
#[allow(clippy::too_many_arguments)]
fn expected_chain_end_params(
    target: ProofTarget,
    mode: SoundnessMode,
    n: usize,
    blake_unrolled: &str,
    blake_bridge: &str,
    blake_final: &str,
    compression_exit: FsvExit,
    end_params: &mut dyn FnMut(ChainProgram) -> Result<[u32; 8], String>,
) -> Result<Vec<ChainLayer>, String> {
    let unrolled_layers = claimed_unrolled_layers(target, mode, n)?;
    if !compression_exit.is_plain() {
        if target < ProofTarget::Compression {
            return Err(format!(
                "a {target:?} artifact has no compression guest to exit with {compression_exit:?}"
            ));
        }
        validate_compression_exit(mode, compression_exit)?;
    }

    let mut chain_layer = |program: ChainProgram| -> Result<ChainLayer, String> {
        let machine = match program {
            ChainProgram::User => SetupMachine::UnrolledFullUnsigned,
            ChainProgram::Fsv(_, _, _, _, machine) => machine,
        };
        Ok(ChainLayer {
            machine,
            end_params: end_params(program)?,
        })
    };

    let mut expected = Vec::with_capacity(n);
    expected.push(chain_layer(ChainProgram::User)?);

    if target == ProofTarget::Base {
        return Ok(expected);
    }

    let unrolled_blake = parse_blake_tag(blake_unrolled)?;

    for layer in 0..unrolled_layers {
        let program = if layer == 0 {
            FsvProgram::UnrolledBaseLayer
        } else {
            FsvProgram::UnrolledRecursionLayer
        };
        expected.push(chain_layer(ChainProgram::Fsv(
            program,
            FsvProfile::Standard,
            unrolled_blake,
            FsvExit::Plain,
            SetupMachine::UnrolledReduced,
        ))?);
    }

    if target == ProofTarget::RecursionUnrolled {
        return Ok(expected);
    }

    // Bridge: the unrolled verifier binary (selected by whether any unrolled layer ran)
    // proved on the UNIFIED machine — its end_params use the unified setups.
    let bridge_program = if unrolled_layers == 0 {
        FsvProgram::UnrolledBaseLayer
    } else {
        FsvProgram::UnrolledRecursionLayer
    };
    let bridge_blake = parse_blake_tag(blake_bridge)?;
    expected.push(chain_layer(ChainProgram::Fsv(
        bridge_program,
        FsvProfile::Standard,
        bridge_blake,
        FsvExit::Plain,
        SetupMachine::Unified,
    ))?);

    // Final: fsv_unified_recursion_layer on the unified machine.
    let final_blake = parse_blake_tag(blake_final)?;
    expected.push(chain_layer(ChainProgram::Fsv(
        FsvProgram::UnifiedRecursionLayer,
        FsvProfile::Standard,
        final_blake,
        FsvExit::Plain,
        SetupMachine::Unified,
    ))?);

    if target >= ProofTarget::Compression {
        for &(role, profile, _) in compression_schedule(mode) {
            let spec = compression_stage(role, profile);
            expected.push(chain_layer(ChainProgram::Fsv(
                spec.program,
                spec.fsv_profile,
                BlakeMode::BlakeSpecialOpcodes,
                guest_exit(spec.fsv_profile, compression_exit),
                spec.setup_machine,
            ))?);
        }
    }

    Ok(expected)
}

/// Bind a verified proof to the program supplied by the caller.
///
/// The cryptographic verifier returns the recursion chain it actually proved
/// in `output[8..16]`: for a base-layer proof `begin(end_params)`, for a
/// recursion layer the hash of the input chain with the verified program's
/// `end_params` recorded at the position of its statement (see
/// `full_statement_verifier::recursion_chain`). That chain
/// authenticates the whole tower of verified programs back to the base
/// program. `expected_chain` is derived from the supplied `--bin`/`--text`
/// and the checked-in fsv binaries only; if the proof proved a chain for a
/// different base program, the two differ and we reject.
fn ensure_recursion_chain_binds_program(
    verifier_output: &[u32; 16],
    expected_chain: &[u32; 8],
) -> Result<(), String> {
    if &verifier_output[8..16] != expected_chain {
        return Err(
            "recursion chain proven by the proof does not match the supplied program".to_string(),
        );
    }
    Ok(())
}

/// Internal consistency of the untrusted artifact: its chain starts at the base layer of its
/// history and holds programs of that history only. The positions of the programs are bound by
/// the verification against the trusted chain.
fn validate_artifact_chain(artifact: &ProofArtifact) -> Result<(), String> {
    let history = &artifact.chain_end_params;
    let (base, programs) = artifact
        .chain
        .end_params()
        .split_first()
        .expect("a chain has a base element");
    let consistent = history.first() == Some(base)
        && programs
            .iter()
            .all(|program| *program == [0; 8] || history[1..].contains(program));
    if !consistent {
        return Err("artifact chain does not match chain_end_params".to_string());
    }
    Ok(())
}

fn validate_continuation_request(
    artifact: &ProofArtifact,
    target: ProofTarget,
) -> Result<(), String> {
    validate_artifact_envelope(artifact)?;
    validate_continuation_targets(artifact.target, target)?;
    chain_unrolled_layers(artifact)?;
    validate_artifact_chain(artifact)
}

fn validate_continuation_targets(current: ProofTarget, target: ProofTarget) -> Result<(), String> {
    if current < target {
        return Ok(());
    }
    if current == target {
        Err(format!(
            "proof artifact is already at target {current:?}; choose a later stage"
        ))
    } else {
        Err(format!(
            "cannot continue proof from {current:?} to {target:?}"
        ))
    }
}

// ==============================================================================
// Program loading / misc helpers
// ==============================================================================

struct LoadedProgram {
    bin_keccak: [u8; 32],
    text_keccak: [u8; 32],
    /// Unpadded words as loaded from disk (backends pad as needed).
    bin_u32: Vec<u32>,
    text_u32: Vec<u32>,
}

fn load_program(source: &ProgramSource) -> Result<LoadedProgram, String> {
    let image = source
        .read()
        .map_err(|err| format!("failed to load program {source}: {err}"))?;
    // The objcopy-equivalent prefix (no ROM padding), so program hashes are the same whether the
    // program came from its ELF or from the `.bin`/`.text` dumps.
    let bin_u32 = image
        .objcopy_binary_words()
        .expect("legacy mode produces the flattened image")
        .to_vec();
    Ok(LoadedProgram {
        bin_keccak: keccak256(&image.objcopy_binary().unwrap()),
        text_keccak: keccak256(&image.text_bytes()),
        bin_u32,
        text_u32: image.text,
    })
}

/// Flat ROM image and text section words of a program, unpadded.
pub fn load_program_words(source: &ProgramSource) -> Result<(Vec<u32>, Vec<u32>), String> {
    let loaded = load_program(source)?;
    Ok((loaded.bin_u32, loaded.text_u32))
}

/// Load `source` and check it is the artifact's program. Callers have accepted the artifact
/// ([`ProofArtifact::validate_expected_mode`]).
fn load_and_validate_program(
    source: &ProgramSource,
    artifact: &ProofArtifact,
) -> Result<LoadedProgram, String> {
    validate_program_security_level(artifact)?;
    let loaded = load_program(source)?;
    validate_program_hashes(&loaded, source, artifact)?;
    Ok(loaded)
}

fn validate_program_security_level(artifact: &ProofArtifact) -> Result<(), String> {
    if artifact.security_level != COMPILED_SECURITY_LEVEL {
        return Err(format!(
            "proof security level ({:?}) does not match binary security level ({:?})",
            artifact.security_level, COMPILED_SECURITY_LEVEL
        ));
    }
    Ok(())
}

fn validate_program_hashes(
    loaded: &LoadedProgram,
    source: &ProgramSource,
    artifact: &ProofArtifact,
) -> Result<(), String> {
    if loaded.bin_keccak != artifact.program_bin_keccak {
        return Err(format!(
            "proof artifact program_bin_keccak does not match the flat image of {source}"
        ));
    }
    if loaded.text_keccak != artifact.program_text_keccak {
        return Err(format!(
            "proof artifact program_text_keccak does not match the text section of {source}"
        ));
    }
    Ok(())
}

pub fn u32_from_hex_string(hex_string: &str) -> Vec<u32> {
    if !hex_string.len().is_multiple_of(8) {
        panic!("Hex string length is not a multiple of 8");
    }

    hex_string
        .as_bytes()
        .chunks(8)
        .map(|chunk| {
            let chunk_str = std::str::from_utf8(chunk).expect("Invalid UTF-8");
            u32::from_str_radix(chunk_str, 16).expect("Invalid hex number")
        })
        .collect()
}

pub fn default_backend_for_build() -> ProverBackend {
    #[cfg(feature = "gpu")]
    {
        ProverBackend::Gpu
    }
    #[cfg(not(feature = "gpu"))]
    {
        ProverBackend::Cpu
    }
}

fn elapsed_ms(start: Instant) -> u64 {
    start.elapsed().as_millis() as u64
}

fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut hasher = Keccak256::new();
    hasher.update(data);
    hasher.finalize().into()
}

#[cfg(test)]
mod compression_tests;

#[cfg(test)]
mod l1_tests;

/// Recursion-binding tests, adapted to `FsvRecursionChain` (no proving
/// required).
#[cfg(test)]
mod recursion_binding_tests {
    use super::*;

    #[test]
    fn cpu_unified_verification_chain_binds_program() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/hashed_fibonacci");
        let [first, second] = ["app_plain.bin", "app_blake2_with_compression.bin"].map(|name| {
            unified_verification_chain_hashes_in_mode(
                &ProgramSource::legacy_binaries_from_bin(dir.join(name)),
                SoundnessMode::PessimisticConjecture,
            )
            .unwrap()
        });
        for hash in first {
            assert!(
                !second.contains(&hash),
                "different guests must have different hashes"
            );
        }
    }

    /// The recursion chain a top-layer proof carries for a base program with
    /// the given `end_params` (the value the verifier authenticates in
    /// `output[8..16]`).
    fn chain_for_program(base_end_params: [u32; 8]) -> [u32; 8] {
        FsvRecursionChain::begin(&base_end_params).record().0
    }

    fn verifier_output_with_chain(chain: [u32; 8]) -> [u32; 16] {
        let mut out = [0u32; 16];
        out[8..16].copy_from_slice(&chain);
        out
    }

    #[test]
    fn accepts_when_proven_chain_matches_supplied_program() {
        let chain = chain_for_program([1, 2, 3, 4, 5, 6, 7, 8]);
        let output = verifier_output_with_chain(chain);
        assert!(ensure_recursion_chain_binds_program(&output, &chain).is_ok());
    }

    /// Regression test for proof replay across programs: a valid proof
    /// generated for program Q must not verify as a proof for a different
    /// program P, even though the program-hash metadata can be freely
    /// rewritten to P's hashes.
    #[test]
    fn rejects_proof_whose_chain_encodes_a_different_program() {
        // Two distinct base programs produce two distinct authenticated chains.
        let chain_p = chain_for_program([10, 11, 12, 13, 14, 15, 16, 17]);
        let chain_q = chain_for_program([99, 98, 97, 96, 95, 94, 93, 92]);
        assert_ne!(
            chain_p, chain_q,
            "different programs must yield different chains"
        );

        // The attacker holds a valid proof for Q; the verifier authenticates
        // Q's chain.
        let proven_output = verifier_output_with_chain(chain_q);

        // Claiming it is a proof for P must be rejected by the binding check.
        let err = ensure_recursion_chain_binds_program(&proven_output, &chain_p)
            .expect_err("a proof whose chain encodes a different program must be rejected");
        assert!(
            err.contains("does not match the supplied program"),
            "unexpected error message: {err}"
        );

        // And it still verifies against the program it was actually
        // generated for.
        assert!(ensure_recursion_chain_binds_program(&proven_output, &chain_q).is_ok());
    }

    fn rebuild_test_history(
        target: ProofTarget,
        mode: SoundnessMode,
        unrolled_layers: usize,
    ) -> FsvRecursionChain {
        let fixed_layers = match target {
            ProofTarget::Base | ProofTarget::RecursionUnrolled => 1,
            ProofTarget::RecursionUnified => 3,
            ProofTarget::Compression | ProofTarget::L1 => 6,
        };
        let tag = BlakeMode::Compression.tag();
        let history = expected_chain_end_params(
            target,
            mode,
            fixed_layers + unrolled_layers,
            tag,
            tag,
            tag,
            FsvExit::Plain,
            &mut |_| Ok([1; 8]),
        )
        .unwrap();
        rebuild_chain(&history).unwrap()
    }

    #[test]
    fn accepts_chain_state_for_artifact_history() {
        use ProofTarget::*;

        for &mode in SoundnessMode::ALL {
            let base = rebuild_test_history(Base, mode, 0);
            assert_eq!(
                ensure_recursion_chain_state(&base, base.record().1, [0; 4]),
                Ok(())
            );

            for unrolled_layers in [0, 1, 4] {
                for target in [RecursionUnrolled, RecursionUnified, Compression, L1] {
                    let history = rebuild_test_history(target, mode, unrolled_layers);
                    let (_, state) = history.record();
                    assert_eq!(ensure_recursion_chain_state(&history, state, state), Ok(()));
                }
            }
        }
    }

    #[test]
    fn accepts_collapsed_standard_unified_rounds_in_artifact_history() {
        let history = rebuild_test_history(
            ProofTarget::RecursionUnified,
            SoundnessMode::PessimisticConjecture,
            1,
        );
        let mut artifact_chain = history;
        artifact_chain.advance(VerifiedProof::UnifiedWithDelegation, &[1; 8]);
        assert_eq!(
            ensure_recursion_chain_state(&artifact_chain, history.record().1, [0, 2, 0, 3]),
            Ok(())
        );
    }

    #[test]
    fn rejects_chain_state_for_mismatching_artifact_history() {
        let mode = SoundnessMode::PessimisticConjecture;
        let target = ProofTarget::RecursionUnified;
        let artifact_chain = rebuild_test_history(target, mode, 2);
        let mismatching_history = rebuild_test_history(target, mode, 4);
        let (digest, state) = artifact_chain.record();
        assert_eq!(digest, mismatching_history.record().0);
        let err =
            ensure_recursion_chain_state(&artifact_chain, mismatching_history.record().1, state)
                .expect_err("artifact history must match the proven chain state");
        assert!(err.starts_with("RecursionChainHistoryMismatch:"));
    }

    /// The chain reconstruction follows the verifier's rule: the first proof of a kind goes
    /// to the lower position of its pair and the next ones to the upper one, a repeat there
    /// is counted, and another program at a position in use is refused, as is going back.
    #[test]
    fn rebuild_chain_walks_by_machine() {
        let layer = |machine, word: u32| ChainLayer {
            machine,
            end_params: [word; 8],
        };
        let base = layer(SetupMachine::UnrolledFullUnsigned, 1);
        let unrolled_base = layer(SetupMachine::UnrolledReduced, 2);
        let unrolled = layer(SetupMachine::UnrolledReduced, 3);
        let bridge = layer(SetupMachine::Unified, 4);
        let unified = layer(SetupMachine::Unified, 5);

        let mut reference = FsvRecursionChain::begin(&base.end_params);
        reference.advance(VerifiedProof::Unrolled, &unrolled_base.end_params);
        reference.advance(VerifiedProof::Unrolled, &unrolled.end_params);
        reference.advance(VerifiedProof::UnifiedWithDelegation, &bridge.end_params);
        reference.advance(VerifiedProof::UnifiedWithDelegation, &unified.end_params);
        let history = [base, unrolled_base, unrolled, bridge, unified];
        let rebuilt = rebuild_chain(&history).unwrap();
        assert_eq!(rebuilt, reference);
        // positions 0..=3 in order, after the base
        let expected_end_params = history.map(|layer| layer.end_params);
        assert_eq!(rebuilt.end_params()[..history.len()], expected_end_params);

        // a repeat changes the counters and not the hash
        let repeated = rebuild_chain(&[
            base,
            unrolled_base,
            unrolled,
            unrolled,
            bridge,
            unified,
            unified,
        ])
        .unwrap();
        assert_eq!(repeated.record().0, reference.record().0);
        let (_, reference_state) = reference.record();
        let (_, repeated_state) = repeated.record();
        assert_eq!(reference_state[..3], [1, 1, 0]);
        assert_eq!(repeated_state[..3], [2, 2, 0]);
        assert_eq!(repeated_state[3], reference_state[3]);

        let other_unified = layer(SetupMachine::Unified, 6);
        assert!(rebuild_chain(&[base, bridge, unified, other_unified])
            .unwrap_err()
            .contains("DifferentProgram"));
        assert!(rebuild_chain(&[base, bridge, unrolled_base])
            .unwrap_err()
            .contains("GoingBack"));
        assert!(rebuild_chain(&[base, base]).is_err());
    }

    /// The statically derived exit point matches the reference behavior on a
    /// synthetic binary and rejects binaries without a unique exit sequence.
    #[test]
    fn find_binary_exit_point_locates_the_exit_loop() {
        let mut binary = vec![0x0000_0013u32; 10]; // nops
        let exit_start = binary.len();
        binary.extend_from_slice(riscv_common::EXIT_TAIL_SEQUENCE);
        binary.extend_from_slice(&[0u32; 4]);

        let exit_pc = find_binary_exit_point(&binary).unwrap();
        assert_eq!(
            exit_pc,
            ((exit_start + riscv_common::EXIT_TAIL_SEQUENCE.len() - 1) * 4) as u32,
            "exit PC must be the final self-loop of the exit sequence"
        );

        assert!(find_binary_exit_point(&[0u32; 32]).is_err());
    }

    #[test]
    fn base_run_must_end_at_the_exit_point() {
        let exit_pc = 0x40;

        assert_eq!(validate_base_exit_pc(exit_pc, exit_pc, 42, None), Ok(()));
        assert_eq!(
            validate_base_exit_pc(exit_pc, 4, 10, Some(10)).unwrap_err(),
            format!(
                "base run ended at PC 0x4 after 10 cycles (cycle bound Some(10)), expected exit PC {exit_pc:#x}"
            )
        );
    }

    /// The exit point of a real shipped program: hashed_fibonacci's `.bin`.
    #[test]
    fn find_binary_exit_point_on_real_binary() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../examples/hashed_fibonacci/app_blake2_with_compression.bin");
        if !path.exists() {
            return; // repo layout changed; the synthetic test still covers the scan
        }
        let (bin, _) = ProgramSource::legacy_binaries_from_bin(&path).load_unpadded();
        find_binary_exit_point(&bin).expect("shipped binary must contain one exit sequence");
    }
}

#[cfg(test)]
mod configuration_tests {
    use super::*;

    #[test]
    fn pipeline_configuration_forwards_assume_canonical_mop_inputs() {
        let mut config = ProgramProverConfig::default();
        assert!(config.assume_canonical_mop_inputs);
        for assume_canonical_mop_inputs in [true, false] {
            config.assume_canonical_mop_inputs = assume_canonical_mop_inputs;
            assert_eq!(
                PipelineBackend::<cpu_execution_prover::CpuBackend>::configuration(&config)
                    .assume_canonical_mop_inputs,
                assume_canonical_mop_inputs
            );
            #[cfg(feature = "gpu")]
            assert_eq!(
                PipelineBackend::<gpu_execution_prover::GpuBackend>::configuration(&config)
                    .assume_canonical_mop_inputs,
                assume_canonical_mop_inputs
            );
        }
    }
}

#[cfg(test)]
mod compression_exit_tests {
    use super::*;
    use riscv_transpiler::oracle::zk_masking::parameters::ORACLE_WORDS;

    const ZK_MODE: SoundnessMode = SoundnessMode::EthproofsSoundnessCalc;

    fn zk_config(
        soundness_mode: SoundnessMode,
        target: ProofTarget,
        ram_size: RamSize,
    ) -> ProgramProverConfig {
        ProgramProverConfig {
            soundness_mode,
            target,
            ram_size,
            compression_exit: FsvExit::ZkMasking,
            ..Default::default()
        }
    }

    #[test]
    fn masking_exit_needs_compression_a_built_guest_and_ram() {
        for target in [ProofTarget::Compression, ProofTarget::L1] {
            for ram_size in [RamSize::Mib128, RamSize::Gib1, RamSize::Gib4] {
                zk_config(ZK_MODE, target, ram_size).validate().unwrap();
            }
        }
        for (config, expected) in [
            (
                zk_config(ZK_MODE, ProofTarget::RecursionUnified, RamSize::Gib1),
                "needs a target with compression",
            ),
            (
                zk_config(
                    SoundnessMode::PessimisticConjecture,
                    ProofTarget::L1,
                    RamSize::Gib1,
                ),
                "no compression guest with the ZkMasking exit is built",
            ),
            (
                zk_config(ZK_MODE, ProofTarget::L1, RamSize::Mib32),
                "above the selected RAM size",
            ),
        ] {
            let error = config.validate().unwrap_err();
            assert!(error.contains(expected), "{expected}: {error}");
        }
        // the plain exit has no requirement
        for &soundness_mode in SoundnessMode::ALL {
            ProgramProverConfig {
                soundness_mode,
                target: ProofTarget::Base,
                ram_size: RamSize::Mib32,
                ..Default::default()
            }
            .validate()
            .unwrap();
        }
    }

    #[test]
    fn masking_exit_selects_only_the_repeatable_compression_guest() {
        let plain = FsvPrograms::load(ProofTarget::L1, ZK_MODE, FsvExit::Plain);
        let zk = FsvPrograms::load(ProofTarget::L1, ZK_MODE, FsvExit::ZkMasking);
        let masking_guest = load_fsv(&FsvDescriptor {
            exit: FsvExit::ZkMasking,
            ..FsvDescriptor::compression(ZK_MODE, FsvProfile::Compression)
        });
        assert_eq!(
            zk.compression_program(CompressionRole::Recurrent),
            (masking_guest.bin(), masking_guest.text())
        );
        assert_ne!(
            zk.compression_program(CompressionRole::Recurrent),
            plain.compression_program(CompressionRole::Recurrent)
        );
        assert_eq!(
            zk.compression_program(CompressionRole::First),
            plain.compression_program(CompressionRole::First)
        );
        let wrap = |fsv: &FsvPrograms| fsv.compression_wrap.as_ref().unwrap().digest();
        assert_eq!(wrap(&zk), wrap(&plain));
        assert_eq!(zk.compression_exit(CompressionRole::First), FsvExit::Plain);
        assert_eq!(
            zk.compression_exit(CompressionRole::Recurrent),
            FsvExit::ZkMasking
        );
        assert_eq!(
            plain.compression_exit(CompressionRole::Recurrent),
            FsvExit::Plain
        );
    }

    fn chain_guests(
        target: ProofTarget,
        mode: SoundnessMode,
        n: usize,
        compression_exit: FsvExit,
    ) -> Result<Vec<(FsvProfile, FsvExit)>, String> {
        let tag = BlakeMode::Compression.tag();
        let mut guests = Vec::new();
        expected_chain_end_params(
            target,
            mode,
            n,
            tag,
            tag,
            tag,
            compression_exit,
            &mut |program| {
                if let ChainProgram::Fsv(_, profile, _, exit, _) = program {
                    guests.push((profile, exit));
                }
                Ok([1; 8])
            },
        )?;
        Ok(guests)
    }

    #[test]
    fn expected_chain_has_the_claimed_exit_at_the_repeatable_compression_layers() {
        use FsvExit::{Plain, ZkMasking};
        use FsvProfile::{Compression, Standard};
        // no unrolled layer: bridge, final, then the three compression layers
        assert_eq!(
            chain_guests(ProofTarget::Compression, ZK_MODE, 6, ZkMasking).unwrap(),
            [
                (Standard, Plain),
                (Standard, Plain),
                (Standard, Plain),
                (Compression, ZkMasking),
                (Compression, ZkMasking),
            ]
        );
        assert!(chain_guests(ProofTarget::Compression, ZK_MODE, 6, Plain)
            .unwrap()
            .iter()
            .all(|(_, exit)| *exit == Plain));
        // a claim that no built guest backs is an error, not a panic
        let error = chain_guests(
            ProofTarget::Compression,
            SoundnessMode::PessimisticConjecture,
            6,
            ZkMasking,
        )
        .unwrap_err();
        assert!(error.contains("no compression guest"), "{error}");
        let error = chain_guests(ProofTarget::RecursionUnified, ZK_MODE, 3, ZkMasking).unwrap_err();
        assert!(error.contains("has no compression guest"), "{error}");
    }

    #[test]
    fn exit_words_are_the_response_to_the_masking_query() {
        for profile in CompressionProfile::ALL {
            assert!(exit_words(FsvExit::Plain, profile).is_empty());
        }
        let profile = CompressionProfile::Step;
        let words = exit_words(FsvExit::ZkMasking, profile);
        assert_eq!(words.len(), ORACLE_WORDS as usize);
        // fresh randomness for every proof
        assert_ne!(words, exit_words(FsvExit::ZkMasking, profile));
    }
}

#[cfg(test)]
mod program_source_tests {
    use super::*;

    #[test]
    #[should_panic(expected = "expected exactly one exit-sequence occurrence, found 0")]
    fn program_prover_rejects_program_without_an_exit_point() {
        use std::{fs, io::Write, path::PathBuf};

        struct ProgramFile(PathBuf);
        impl Drop for ProgramFile {
            fn drop(&mut self) {
                let _ = fs::remove_file(&self.0);
            }
        }

        let path = std::env::temp_dir().join(format!(
            "prover_pipeline_no_exit_{}.bin",
            std::process::id()
        ));
        let mut file = fs::File::create_new(&path).unwrap();
        let program = ProgramFile(path);
        file.write_all(&0x0000_0013u32.to_le_bytes()).unwrap();
        drop(file);
        let source = ProgramSource::legacy_binaries(&program.0, &program.0);
        let config = ProgramProverConfig {
            target: ProofTarget::Base,
            backend: ProverBackend::Cpu,
            ..ProgramProverConfig::default()
        };
        let _prover = ProgramProver::new(source, config).unwrap();
    }

    /// Both program forms feed the same bytes to the backends and to the artifact hashes: the
    /// dumps verbatim, the ELF through its objcopy-equivalent image and text section.
    #[test]
    fn program_sources_load_consistently() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");

        let bin = root.join("examples/hashed_fibonacci/app_blake2_with_compression.bin");
        let dumps = load_program(&ProgramSource::legacy_binaries_from_bin(&bin)).unwrap();
        let bin_bytes = std::fs::read(&bin).unwrap();
        let text_bytes = std::fs::read(bin.with_extension("text")).unwrap();
        assert_eq!(dumps.bin_keccak, keccak256(&bin_bytes));
        assert_eq!(dumps.text_keccak, keccak256(&text_bytes));
        assert_eq!(dumps.bin_u32.len() * 4, bin_bytes.len());
        assert_eq!(dumps.text_u32.len() * 4, text_bytes.len());

        let elf = root.join(
            "tools/gkr_verifier/circuit_verifiers/pessimistic_conjecture/add_sub_lui_auipc_mop.elf",
        );
        let source = ProgramSource::elf(&elf);
        let loaded = load_program(&source).unwrap();
        let (bin_u32, text_u32) = source.load_unpadded();
        assert_eq!(loaded.bin_u32, bin_u32);
        assert_eq!(loaded.text_u32, text_u32);
        assert!(!text_u32.is_empty());
        assert!(loaded.bin_u32.starts_with(&loaded.text_u32));
        let image = source.read().unwrap();
        let bin_bytes = image.objcopy_binary().unwrap();
        let text_bytes = image.text_bytes();
        assert_eq!(loaded.bin_keccak, keccak256(&bin_bytes));
        assert_eq!(loaded.text_keccak, keccak256(&text_bytes));
        assert_eq!(loaded.bin_u32.len() * 4, bin_bytes.len());
        assert_eq!(loaded.text_u32.len() * 4, text_bytes.len());
        assert_ne!(loaded.bin_keccak, loaded.text_keccak);
    }
}

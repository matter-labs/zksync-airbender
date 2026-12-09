use base64::Engine;
use clap::{error::ErrorKind, CommandFactory, Parser, Subcommand, ValueEnum};
use prover_pipeline::{
    default_backend_for_build, deserialize_from_file, load_program_words, serialize_to_file,
    u32_from_hex_string, FsvExit, ProgramProver, ProgramProverConfig, ProgramSource, ProofArtifact,
    ProofTarget, ProverBackend, RamSize, RecursionPath, SoundnessMode,
};
use reqwest::blocking::Client;
use riscv_transpiler::ir::simple_instruction_set::preprocess_bytecode;
use riscv_transpiler::ir::{
    DecodingOptions, FullUnsignedMachineDecoderConfig, ReducedMachineDecoderConfig,
};
use riscv_transpiler::vm::{DelegationsCounters, RamWithRomRegion, SimpleTape, State, VM};
use serde::Serialize;
use serde_json::Value;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::{fs, iter};

use riscv_transpiler::abstractions::non_determinism::QuasiUARTSource;

const DEFAULT_CYCLES: usize = 32_000_000;
const DEFAULT_RUN_RAM_BOUND_BYTES: usize = 1 << 30;

#[derive(Parser)]
#[command(version, about, long_about = None)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Clone, Debug, Default, ValueEnum, Parser)]
enum InputType {
    #[default]
    Hex,
    ProverInputJson,
}

#[derive(Clone, Debug, Parser, Default)]
struct InputConfig {
    #[arg(long)]
    input_file: Option<String>,

    #[arg(long, value_enum, default_value = "hex")]
    input_type: InputType,

    #[arg(long)]
    input_rpc: Option<String>,
    #[arg(long)]
    input_batch: Option<u64>,
}

#[derive(Clone, Debug, Parser)]
struct BackendSettings {
    /// Cycle limit for the proved program. Proving fails if execution stops before the
    /// program's exit point. Execution is unlimited when the flag is absent.
    #[arg(long)]
    cycles_bound: Option<u32>,
    #[arg(long, value_enum, default_value = "1gib")]
    ram_size: RamSize,
    /// Prove the repeatable compression guest in its build that ends with the zero-knowledge
    /// masking sequence. Only for targets with compression, in a soundness mode that has such
    /// a guest. The sequence writes anywhere in the 64 MiB that the inits and teardowns of the
    /// 2^23 trace cover, so `--ram-size 32mib` is rejected.
    #[arg(long)]
    zk_compression_exit: bool,
    /// Proving thread pool size; every core when absent.
    #[arg(long)]
    worker_threads: Option<usize>,
    /// Replay threads; the backend's default when absent.
    #[arg(long)]
    replay_threads: Option<usize>,
    /// GPU device arena size; auto selects according to available device memory.
    #[cfg(feature = "gpu")]
    #[arg(long, value_enum, default_value = "auto")]
    gpu_memory_preset: GpuMemoryPreset,
}

#[cfg(feature = "gpu")]
#[derive(Clone, Copy, Debug, ValueEnum)]
enum GpuMemoryPreset {
    Auto,
    #[value(name = "30gib")]
    GiB30,
    #[value(name = "21gib")]
    GiB21,
}

#[cfg(feature = "gpu")]
impl From<GpuMemoryPreset> for prover_pipeline::MemoryPreset {
    fn from(preset: GpuMemoryPreset) -> Self {
        match preset {
            GpuMemoryPreset::Auto => Self::Auto,
            GpuMemoryPreset::GiB30 => Self::GiB30,
            GpuMemoryPreset::GiB21 => Self::GiB21,
        }
    }
}

/// `--soundness-mode` values: the [`SoundnessMode::cli_name`] spellings.
fn soundness_mode_parser() -> impl clap::builder::TypedValueParser<Value = SoundnessMode> {
    use clap::builder::TypedValueParser;
    clap::builder::PossibleValuesParser::new(SoundnessMode::ALL.iter().map(|mode| mode.cli_name()))
        .map(|name: String| SoundnessMode::from_cli_name(&name).expect("a possible value"))
}

#[derive(Clone, Debug, Parser)]
struct SoundnessArgs {
    /// Soundness mode of every proof layer and of its verifier; an input artifact in another mode
    /// is rejected.
    #[arg(
        long,
        value_parser = soundness_mode_parser(),
        default_value = SoundnessMode::DEFAULT.cli_name()
    )]
    soundness_mode: SoundnessMode,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum ChainHashTarget {
    RecursionUnified,
    L1,
}

#[derive(Clone, Debug, ValueEnum)]
enum RunMachine {
    FullUnsigned,
    Reduced,
}

#[derive(Subcommand)]
enum Commands {
    /// Generate proof artifact for a single input.
    Prove {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        input: InputConfig,
        #[arg(long, default_value = "output")]
        output_dir: String,
        #[arg(long, default_value = "proof.json")]
        output_file: String,
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        #[arg(long, default_value_t = 0)]
        batch_id: u64,
        #[clap(flatten)]
        soundness: SoundnessArgs,

        #[clap(flatten)]
        settings: BackendSettings,
    },
    /// Generate proof artifacts for many input files.
    ProveBatch {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[arg(long)]
        input_file: Vec<String>,
        #[arg(long, value_enum, default_value = "hex")]
        input_type: InputType,
        #[arg(long, default_value = "output")]
        output_dir: String,
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        #[arg(long, default_value_t = 0)]
        batch_id_base: u64,
        #[clap(flatten)]
        soundness: SoundnessArgs,

        #[clap(flatten)]
        settings: BackendSettings,
    },
    /// Continue staged proving from an existing proof artifact.
    ContinueProof {
        #[arg(short, long)]
        proof: String,
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[arg(long, default_value = "output")]
        output_dir: String,
        #[arg(long, default_value = "proof.json")]
        output_file: String,
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        #[clap(flatten)]
        settings: BackendSettings,
    },
    /// Verify a single proof artifact.
    Verify {
        #[arg(short, long)]
        proof: String,
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        /// Trusted parameters produced for this program and soundness mode.
        #[arg(long)]
        trusted_params: Option<String>,
    },
    /// Compute trusted verification parameters for a program and soundness mode.
    TrustedParams {
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        /// Last stage whose trusted records are needed (the L1 wrap has no record).
        #[arg(long, value_enum, default_value = "recursion-unified")]
        target: ProofTarget,
        #[arg(long, value_enum)]
        backend: Option<ProverBackend>,
        /// Record the compression guest that ends with the zero-knowledge masking sequence,
        /// for the proofs made with `--zk-compression-exit`.
        #[arg(long)]
        zk_compression_exit: bool,
        #[arg(short, long)]
        output: String,
    },
    /// Print the recursion chain hashes of a program's proofs, one per recursion path: proofs
    /// whose base run took 0, 1 or 2+ unrolled recursion layers.
    ///
    /// It walks the chains that the pipeline produces up to the L1 wrap, for every number of
    /// unrolled layers that the L1 verifier of the mode accepts, and prints each distinct chain
    /// hash once. A chain hash commits to the program at every recorded position of the chain,
    /// not to how many proofs a position has, so there are three per program, target and mode.
    /// Progress output goes to stderr, the result alone to stdout.
    L1ChainHashes {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        soundness: SoundnessArgs,
        /// Stage whose chain is printed: `l1` is the `auxInput` the EVM verifier reports,
        /// `recursion-unified` the chain of a final unified-layer proof.
        #[arg(long, value_enum, default_value = "l1")]
        target: ChainHashTarget,
        /// The chains of the proofs made with `--zk-compression-exit`: the repeatable
        /// compression guest ends with the zero-knowledge masking sequence. Only for
        /// `--target l1`, in a soundness mode that has such a guest.
        #[arg(long)]
        zk_compression_exit: bool,
        /// Print a JSON object instead of one line per recursion path.
        #[arg(long)]
        json: bool,
    },
    /// Run binary via the transpiler VM.
    Run {
        /// Flat ROM image (`objcopy -O binary`); pair with `--text`, or use `--elf` instead.
        #[arg(short, long, required_unless_present = "elf", conflicts_with = "elf")]
        bin: Option<String>,
        /// Text section dump; derived from `--bin` when omitted.
        #[arg(long, conflicts_with = "elf")]
        text: Option<String>,
        /// The linked ELF file, replacing `--bin`/`--text`.
        #[arg(long)]
        elf: Option<String>,
        #[clap(flatten)]
        input: InputConfig,
        #[arg(long)]
        cycles: Option<usize>,
        #[arg(long, num_args = 1.., value_delimiter = ',')]
        expected_results: Option<Vec<u32>>,
        #[arg(long, value_enum, default_value = "full-unsigned")]
        machine: RunMachine,
    },
}

#[derive(Debug, Serialize)]
struct BatchSummary {
    soundness_mode: &'static str,
    items: Vec<BatchSummaryItem>,
}

#[derive(Debug, Serialize)]
struct BatchSummaryItem {
    input_file: String,
    output_file: String,
    batch_id: u64,
    total_ms: u64,
}

fn fetch_data_from_json_rpc(url: &str) -> Result<Option<String>, reqwest::Error> {
    let client = Client::new();
    let response = client.post(url).send()?.json::<Value>()?;

    match &response["result"] {
        Value::String(data) => {
            let tmp_data = data.strip_prefix("0x").unwrap_or(data);
            Ok(Some(tmp_data.to_string()))
        }
        _ => Ok(None),
    }
}

fn fetch_input_data(input: &InputConfig) -> Result<Option<Vec<u32>>, reqwest::Error> {
    let (data, input_type) = if let Some(input_file) = &input.input_file {
        (
            Some(fs::read_to_string(input_file).unwrap().trim().to_string()),
            input.input_type.clone(),
        )
    } else if let Some(url) = &input.input_rpc {
        (fetch_data_from_json_rpc(url)?, InputType::ProverInputJson)
    } else {
        return Ok(None);
    };

    parse_input_data(data, input_type)
}

fn parse_input_data(
    data: Option<String>,
    input_type: InputType,
) -> Result<Option<Vec<u32>>, reqwest::Error> {
    match input_type {
        InputType::Hex => Ok(data.map(|d| u32_from_hex_string(&d))),
        InputType::ProverInputJson => {
            if let Some(data) = data {
                let json: Value = serde_json::from_str(&data).expect("Failed to parse JSON");
                let prover_input = json["prover_input"].as_str().unwrap_or_default();

                let decoded = base64::engine::general_purpose::STANDARD
                    .decode(prover_input)
                    .expect("Failed to decode base64 input");

                let prover_input: Vec<u32> = decoded
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|chunk| u32::from_le_bytes(*chunk))
                    .collect();
                Ok(Some(prover_input))
            } else {
                Ok(None)
            }
        }
    }
}

/// Construct the prover configuration from CLI backend settings.
fn make_prover_config(
    soundness_mode: SoundnessMode,
    target: ProofTarget,
    backend: Option<ProverBackend>,
    settings: BackendSettings,
) -> ProgramProverConfig {
    ProgramProverConfig {
        soundness_mode,
        target,
        backend: backend.unwrap_or_else(default_backend_for_build),
        cycles_bound: settings.cycles_bound,
        ram_size: settings.ram_size,
        compression_exit: compression_exit(settings.zk_compression_exit),
        worker_threads: settings.worker_threads,
        replay_threads: settings.replay_threads,
        #[cfg(feature = "gpu")]
        gpu_memory_preset: settings.gpu_memory_preset.into(),
        ..ProgramProverConfig::default()
    }
}

fn compression_exit(zk_compression_exit: bool) -> FsvExit {
    if zk_compression_exit {
        FsvExit::ZkMasking
    } else {
        FsvExit::Plain
    }
}

fn write_artifact(artifact: &ProofArtifact, output_dir: &str, output_file: &str) {
    let output_path = Path::new(output_dir).join(output_file);
    if let Some(parent) = output_path.parent() {
        fs::create_dir_all(parent).expect("Failed to create output directory");
    }
    if output_path
        .extension()
        .is_some_and(|extension| extension == "zlib")
    {
        proof_fixtures::write_file(&output_path, artifact);
    } else {
        let file = fs::File::create(&output_path).expect("Failed to create proof artifact");
        let mut writer = BufWriter::new(file);
        serde_json::to_writer(&mut writer, artifact).expect("Failed to serialize proof artifact");
        writer.flush().expect("Failed to write proof artifact");
    }
    println!("Proof artifact written to {}", output_path.display());
}

fn read_artifact(path: &str) -> ProofArtifact {
    if Path::new(path)
        .extension()
        .is_some_and(|extension| extension == "zlib")
    {
        proof_fixtures::read_file(path)
    } else {
        deserialize_from_file(path)
    }
}

fn main() {
    env_logger::Builder::from_env(env_logger::Env::default().default_filter_or("info"))
        .format_timestamp_millis()
        .format_module_path(false)
        .format_target(false)
        .init();

    // Proving (and the embedded verifiers) needs a much bigger stack than the
    // default main-thread stack; run all commands on a big-stack thread
    // (equivalent to RUST_MIN_STACK=1GiB for spawned threads).
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run_cli)
        .expect("failed to spawn main worker thread")
        .join()
        .expect("main worker thread panicked");
}

fn run_cli() {
    let cli = Cli::parse();

    match cli.command {
        Commands::Prove {
            bin,
            text,
            elf,
            input,
            output_dir,
            output_file,
            target,
            backend,
            batch_id,
            soundness: SoundnessArgs { soundness_mode },
            settings,
        } => {
            let source = program_source(bin, text, elf);
            let prover_config = make_prover_config(soundness_mode, target, backend, settings);

            let mut prover = ProgramProver::new(source, prover_config)
                .unwrap_or_else(|e| panic!("Failed to create prover: {}", e));
            let input_words = fetch_input_data(&input)
                .expect("Failed to fetch input")
                .unwrap_or_default();
            let artifact = prover
                .prove_words(batch_id, input_words)
                .unwrap_or_else(|e| panic!("Proving failed: {}", e));

            write_artifact(&artifact, &output_dir, &output_file);
        }
        Commands::ProveBatch {
            bin,
            text,
            elf,
            input_file,
            input_type,
            output_dir,
            target,
            backend,
            batch_id_base,
            soundness: SoundnessArgs { soundness_mode },
            settings,
        } => {
            let source = program_source(bin, text, elf);
            let prover_config = make_prover_config(soundness_mode, target, backend, settings);

            let mut prover = ProgramProver::new(source, prover_config)
                .unwrap_or_else(|e| panic!("Failed to create prover: {}", e));

            fs::create_dir_all(&output_dir).expect("Failed to create output directory");

            let mut summary = BatchSummary {
                soundness_mode: soundness_mode.cli_name(),
                items: Vec::new(),
            };

            for (idx, input_path) in input_file.iter().enumerate() {
                let input_data = fs::read_to_string(input_path)
                    .unwrap_or_else(|e| panic!("Failed to read {}: {}", input_path, e));

                let parsed_words =
                    parse_input_data(Some(input_data.trim().to_string()), input_type.clone())
                        .expect("Failed to parse input")
                        .unwrap_or_default();

                let batch_id = batch_id_base + idx as u64;
                let artifact = prover
                    .prove_words(batch_id, parsed_words)
                    .unwrap_or_else(|e| panic!("Proving failed for {}: {}", input_path, e));

                let output_file = format!("proof_{}.json", idx);
                write_artifact(&artifact, &output_dir, &output_file);

                summary.items.push(BatchSummaryItem {
                    input_file: input_path.clone(),
                    output_file,
                    batch_id,
                    total_ms: artifact.timings_ms.total_ms,
                });
            }

            let summary_path = Path::new(&output_dir).join("batch_summary.json");
            serialize_to_file(&summary, &summary_path);
            println!("Batch summary written to {}", summary_path.display());
        }
        Commands::ContinueProof {
            proof,
            bin,
            text,
            elf,
            output_dir,
            output_file,
            target,
            backend,
            soundness: SoundnessArgs { soundness_mode },
            settings,
        } => {
            let prover_config = make_prover_config(soundness_mode, target, backend, settings);
            let input_artifact = read_artifact(&proof);
            let source = program_source(bin, text, elf);

            let mut prover = ProgramProver::new(source, prover_config)
                .unwrap_or_else(|e| panic!("Failed to create prover: {}", e));
            let artifact = prover
                .continue_artifact(input_artifact)
                .unwrap_or_else(|e| panic!("Continuation failed: {}", e));

            write_artifact(&artifact, &output_dir, &output_file);
        }
        Commands::Verify {
            proof,
            bin,
            text,
            elf,
            soundness: SoundnessArgs { soundness_mode },
            trusted_params,
        } => {
            let artifact = read_artifact(&proof);
            let source = program_source(bin, text, elf);
            let trusted: Option<prover_pipeline::TrustedParams> = trusted_params
                .as_ref()
                .map(|path| deserialize_from_file(path));
            let output = prover_pipeline::verify_artifact_with_trusted_params_in_mode(
                &artifact,
                &source,
                soundness_mode,
                trusted.as_ref(),
            )
            .unwrap_or_else(|e| panic!("Verification failed: {}", e));
            if artifact.target == ProofTarget::L1 {
                println!(
                    "COMPRESSION SIDECAR AND CHAIN ARE VALID. Proth proof was not verified. output={:?}",
                    output
                );
            } else {
                println!("PROOF IS VALID. output={:?}", output);
            }
        }
        Commands::TrustedParams {
            bin,
            text,
            elf,
            soundness: SoundnessArgs { soundness_mode },
            target,
            backend,
            zk_compression_exit,
            output,
        } => {
            let source = program_source(bin, text, elf);
            let params = prover_pipeline::compute_trusted_params(
                &source,
                soundness_mode,
                target,
                backend.unwrap_or_else(default_backend_for_build),
                compression_exit(zk_compression_exit),
            )
            .unwrap_or_else(|error| panic!("Trusted parameter construction failed: {error}"));
            prover_pipeline::serialize_to_file(&params, &output);
        }
        Commands::L1ChainHashes {
            bin,
            text,
            elf,
            soundness: SoundnessArgs { soundness_mode },
            target,
            zk_compression_exit,
            json,
        } => {
            let source = program_source(bin, text, elf);
            let (proof_target, exit) = match target {
                ChainHashTarget::RecursionUnified => {
                    if zk_compression_exit {
                        Cli::command()
                            .error(
                                ErrorKind::ArgumentConflict,
                                "--zk-compression-exit needs --target l1: the unified chain \
                                 ends before compression and is the same for both exits",
                            )
                            .exit();
                    }
                    (ProofTarget::RecursionUnified, None)
                }
                ChainHashTarget::L1 => {
                    (ProofTarget::L1, Some(compression_exit(zk_compression_exit)))
                }
            };
            let paths = prover_pipeline::recursion_paths_in_mode(
                &source,
                soundness_mode,
                proof_target,
                exit.unwrap_or(FsvExit::Plain),
            )
            .unwrap_or_else(|error| panic!("Chain hash derivation failed: {error}"));
            print_chain_hashes(&paths, soundness_mode, target, exit, json);
        }
        Commands::Run {
            bin,
            text,
            elf,
            input,
            cycles,
            expected_results,
            machine,
        } => {
            let input_words = fetch_input_data(&input)
                .expect("Failed to fetch input")
                .unwrap_or_default();
            let source = program_source(bin, text, elf);
            run_binary(
                &source,
                cycles.unwrap_or(DEFAULT_CYCLES),
                input_words,
                expected_results,
                machine,
            );
        }
    }
}

/// A recursion path's label: its unrolled recursion layers, the last path open-ended ("2+").
fn recursion_path_label(path: &RecursionPath, last: bool) -> String {
    let (start, end) = (path.unrolled_layers.start(), path.unrolled_layers.end());
    if last {
        format!("{start}+")
    } else if start == end {
        start.to_string()
    } else {
        format!("{start}-{end}")
    }
}

/// A chain hash as the bytes32 L1 reads from registers x18..x25: every word little-endian, in
/// register order.
fn chain_hash_bytes32_hex(hash: &[u32; 8]) -> String {
    let hex: String = prover_pipeline::chain_hash_bytes32(hash)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    format!("0x{hex}")
}

/// The result goes to stdout alone; progress and timing output goes to stderr. `exit` is the
/// compression exit of the chains, `None` for the unified chains, which end before compression.
fn print_chain_hashes(
    paths: &[RecursionPath],
    soundness_mode: SoundnessMode,
    target: ChainHashTarget,
    exit: Option<FsvExit>,
    json: bool,
) {
    let target = target
        .to_possible_value()
        .expect("no skipped variants")
        .get_name()
        .to_string();
    let labelled = paths.iter().enumerate().map(|(i, path)| {
        (
            recursion_path_label(path, i + 1 == paths.len()),
            chain_hash_bytes32_hex(&path.chain_hash()),
        )
    });
    if json {
        let chain_hashes: serde_json::Map<String, Value> =
            labelled.map(|(label, hash)| (label, hash.into())).collect();
        let output = serde_json::json!({
            "soundness_mode": soundness_mode.cli_name(),
            "target": target,
            "compression_exit": exit,
            "chain_hashes": chain_hashes,
        });
        println!("{}", serde_json::to_string_pretty(&output).unwrap());
    } else {
        let exit = exit
            .map(|exit| format!(", compression exit {exit:?}"))
            .unwrap_or_default();
        println!(
            "soundness mode {}, target {target}{exit}",
            soundness_mode.cli_name()
        );
        for (label, hash) in labelled {
            let label = format!("unrolled layers {label}:");
            println!("{label:<20}{hash}");
        }
    }
}

fn program_source(bin: Option<String>, text: Option<String>, elf: Option<String>) -> ProgramSource {
    match (bin, text, elf) {
        (Some(bin), Some(text), None) => ProgramSource::legacy_binaries(bin, text),
        (Some(bin), None, None) => ProgramSource::legacy_binaries_from_bin(bin),
        (None, None, Some(elf)) => ProgramSource::elf(elf),
        _ => unreachable!("clap enforces exactly one of --bin / --elf"),
    }
}

fn run_binary(
    source: &ProgramSource,
    cycles: usize,
    input_data: Vec<u32>,
    expected_results: Option<Vec<u32>>,
    machine: RunMachine,
) {
    let (binary_image, text_section) =
        load_program_words(source).unwrap_or_else(|e| panic!("Failed to load program: {}", e));

    let (registers, finished) = match machine {
        RunMachine::FullUnsigned => run_binary_with_decoder::<FullUnsignedMachineDecoderConfig>(
            &binary_image,
            &text_section,
            cycles,
            input_data,
        ),
        RunMachine::Reduced => run_binary_with_decoder::<ReducedMachineDecoderConfig>(
            &binary_image,
            &text_section,
            cycles,
            input_data,
        ),
    };

    if !finished {
        println!(
            "Program did not finish within {} cycles; reporting current register state",
            cycles
        );
    }

    let result = registers[10..26]
        .iter()
        .map(|x| format!("{}", x))
        .collect::<Vec<_>>()
        .join(", ");
    println!("Result: {}", result);

    if let Some(expected_results) = expected_results {
        for (i, (a, b)) in registers[10..18]
            .iter()
            .zip(expected_results.iter().chain(iter::repeat(&0)))
            .enumerate()
        {
            if a != b {
                panic!(
                    "Expected result mismatch at x{}: got {}, expected {}",
                    10 + i,
                    a,
                    b
                );
            }
        }
    }
}

fn run_binary_with_decoder<D: DecodingOptions>(
    binary_image: &[u32],
    text_section: &[u32],
    cycles: usize,
    input_data: Vec<u32>,
) -> ([u32; 32], bool) {
    // The CLI now mirrors the active proving path: ROM comes from `.bin`, while
    // instruction decoding comes from the paired `.text` section.
    let instructions = preprocess_bytecode::<D, true>(text_section);
    let tape = SimpleTape::new(&instructions);
    let mut ram = RamWithRomRegion::<{ common_constants::ROM_SECOND_WORD_BITS }>::from_rom_content(
        binary_image,
        DEFAULT_RUN_RAM_BOUND_BYTES,
    );

    // We only need final registers for `cli run`, so counters are enough and
    // the no-op snapshotter keeps the execution path lightweight.
    let mut state = State::initial_with_counters(DelegationsCounters::default());
    let mut non_determinism_source = QuasiUARTSource::new_with_reads(input_data);
    let finished = VM::<DelegationsCounters>::run_basic_unrolled::<
        _,
        _,
        _,
        prover::field::baby_bear::base::BabyBearField,
    >(
        &mut state,
        &mut ram,
        &mut (),
        &tape,
        cycles,
        &mut non_determinism_source,
    );

    (state.registers.map(|register| register.value), finished)
}

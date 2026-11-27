//! L1 wrap proof -> `GkrWhirVerifier` calldata, for provers that submit wrap proofs on L1.
//!
//! Mirrors what the committed verifiers and `tests/flatten_calldata.rs` use: the wrap circuit
//! layout of the soundness mode, its packed `ProverConfig` with the naive same-size sumcheck
//! schedule (transcript-identical to the windowed prover schedule), and setup frontier level 10.

use prover::definitions::SoundnessMode;
use prover::gkr::prover::OperationMode;
use prover::gkr::prover_config::example_configs::l1_wrap;
use prover::gkr::prover_config::ProverConfig;

use crate::encoding::{encode_single_tx, FormatParams};
use crate::seed::{Circuit, Proof};

/// Setup frontier level the committed verifiers embed (both modes).
pub const SETUP_FRONTIER_LEVEL: usize = 9;

const LAYOUT_2_21: &str = include_str!(
    "../../circuit_defs/unrolled_circuits/unified_reduced_machine_proth120_2_21/generated/layout.json"
);
const LAYOUT_2_22: &str = include_str!(
    "../../circuit_defs/unrolled_circuits/unified_reduced_machine_proth120_2_22/generated/layout.json"
);

/// The wrap circuit of `mode` (2^21 pessimistic, 2^22 Ethproofs).
pub fn wrap_circuit(mode: SoundnessMode) -> Circuit {
    let layout = match mode {
        SoundnessMode::PessimisticConjecture => LAYOUT_2_21,
        SoundnessMode::EthproofsSoundnessCalc => LAYOUT_2_22,
    };
    serde_json::from_str(layout).expect("embedded wrap circuit layout")
}

/// The wrap `ProverConfig` the verifier consumes.
pub fn wrap_prover_config(mode: SoundnessMode) -> ProverConfig {
    let mut config = l1_wrap::packed_prover_config_in_mode(mode);
    config.same_size_sumcheck_schedule = prover::gkr::prover_config::naive_same_size_schedule();
    config
}

/// Raw calldata (no selector) for the `GkrWhirVerifier` generated for `mode`.
pub fn l1_wrap_calldata(mode: SoundnessMode, proof: &Proof, operation_mode: &OperationMode) -> Vec<u8> {
    encode_single_tx(
        &wrap_circuit(mode),
        proof,
        operation_mode,
        &wrap_prover_config(mode),
        &FormatParams {
            setup_frontier_level: SETUP_FRONTIER_LEVEL,
        },
    )
    .bytes
}

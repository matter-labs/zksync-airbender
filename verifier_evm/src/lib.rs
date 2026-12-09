//! `verifier_evm` — generate the on-chain (EVM/Yul) GKR+WHIR verifier for a Proth120 circuit,
//! and flatten a proof into the calldata it consumes.
//!
//! [`generate_wrap_verifier`] renders the GKR/WHIR verifier and its setup data contract
//! from a circuit, ProverConfig, soundness mode, frontier level, wrap top bits and setup data.
//! The source uses the wrap top bits derived from circuit geometry and the guest address space,
//! and accepts only the recursion chain states that `full_statement_verifier::recursion_chain`
//! permits on L1 for the soundness mode.
//! The constructor takes the registry and setup addresses, setup runtime hash and final PC.
//! Proof acceptance reports the verified statement to the selected registry.
//! Deployment targets Osaka's contract size limits.
//!
//! [`encoding::encode_single_tx`] encodes a proof as compressed calldata, and
//! [`verified_mark`] computes the statement returned and reported by the verifier.
//! [`seed`] builds the transcript preimage and verified statement.
//!
//! Nothing in `src/` reads on-disk fixtures; the Solidity templates are embedded via
//! `include_str!`. Intermediate/debug artifacts live under `debug_data/` and are produced by
//! tests, never by these functions.

pub mod encoding;
mod flatten;
pub mod generator;
pub mod seed;

pub use generator::{emit_circuit_yul, generate_wrap_verifier, SetupDataContract, WrapContracts};
pub use seed::{commit_seed_preimage, verified_mark, VerifiedMark};

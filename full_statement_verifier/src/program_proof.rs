extern crate alloc;

use crate::definitions::DELEGATION_TYPES;
use crate::recursion_chain::RecursionChain;
use crate::recursion_chain::{MAX_RECURSION_CHAIN_ELEMENTS, RECURSION_CHAIN_REGISTER_WORDS};
use ::verifier_common::BlakeMode;
use alloc::collections::BTreeMap;
use common_constants::{
    ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX, JUMP_BRANCH_SLT_CIRCUIT_FAMILY_IDX,
    LOAD_STORE_SUBWORD_ONLY_CIRCUIT_FAMILY_IDX, LOAD_STORE_WORD_ONLY_CIRCUIT_FAMILY_IDX,
    MUL_DIV_CIRCUIT_FAMILY_IDX, REDUCED_MACHINE_CIRCUIT_FAMILY_IDX,
    SHIFT_BINARY_CIRCUIT_FAMILY_IDX,
};
use common_constants::{INITIAL_TIMESTAMP, TIMESTAMP_STEP};
use verifier_common::cs::definitions::TimestampScalar;
use verifier_common::cs::gkr_compiler::GKRCircuitArtifact;
use verifier_common::cs::utils::split_timestamp;
use verifier_common::field::baby_bear::{base::BabyBearField, ext4::BabyBearExt4};
use verifier_common::prover::definitions::FinalRegisterValue;
use verifier_common::prover::{gkr::prover::GKRProof, merkle_trees::DefaultTreeConstructor};

/// This struct contains the proof data for a single program execution.
/// It has both metadata and proofs themselves.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ProgramProof {
    pub riscv_proofs:
        BTreeMap<u32, Vec<GKRProof<BabyBearField, BabyBearExt4, DefaultTreeConstructor>>>,
    pub compiled_riscv_circuits: BTreeMap<u32, GKRCircuitArtifact<BabyBearField>>,
    pub inits_and_teardown_proofs:
        Vec<GKRProof<BabyBearField, BabyBearExt4, DefaultTreeConstructor>>,
    pub inits_and_teardowns_circuit: Option<GKRCircuitArtifact<BabyBearField>>,
    pub delegation_proofs:
        BTreeMap<u32, Vec<GKRProof<BabyBearField, BabyBearExt4, DefaultTreeConstructor>>>,
    pub compiled_delegation_circuits: BTreeMap<u32, GKRCircuitArtifact<BabyBearField>>,
    pub register_final_values: Vec<FinalRegisterValue>,
    pub final_pc: u32,
    pub final_timestamp: TimestampScalar,
    pub end_params: [u32; 8],
    /// End parameters of the recursion chain, one record per element: the words that a
    /// verifier of this proof reads, in order, as the preimage of registers 18-25.
    pub recursion_chain_preimage: Option<[[u32; 8]; MAX_RECURSION_CHAIN_ELEMENTS]>,
    pub pow_challenge: u64,
    #[serde(default)]
    pub num_it_circuits: Option<u32>,
}

impl ProgramProof {
    pub fn get_num_delegation_proofs_for_type(&self, delegation_type: u32) -> u32 {
        if let Some(proofs) = self.delegation_proofs.get(&delegation_type) {
            proofs.len() as u32
        } else {
            0
        }
    }

    /// Executed cycle count implied by the proof's final timestamp.
    #[must_use]
    pub const fn executed_cycles(&self) -> u64 {
        (self.final_timestamp - INITIAL_TIMESTAMP) / TIMESTAMP_STEP
    }

    /// Record the recursion chain this proof extends: the preimage of
    /// [`Self::recursion_chain_hash`], that a verifier of this proof reads after the proof.
    ///
    /// # Panics
    ///
    /// If `chain` is not the one that the proven program left in its final registers: a
    /// verifier of this proof would reject such a preimage.
    pub fn set_recursion_chain<const REDUCED_ROUNDS: bool>(
        &mut self,
        chain: &RecursionChain<REDUCED_ROUNDS>,
    ) {
        let (hash, state) = chain.record();
        assert_eq!(
            hash,
            self.recursion_chain_hash(),
            "recursion chain hash differs from registers 18-25 of the proof"
        );
        assert_eq!(
            state,
            self.recursion_chain_state(),
            "recursion chain state differs from registers 26-29 of the proof"
        );
        self.recursion_chain_preimage = Some(*chain.end_params());
    }

    /// Hash of the recursion chain that the proven program left in registers 18-25: the
    /// first output of `RecursionChain::record`. A base program leaves zeroes there.
    #[must_use]
    pub fn recursion_chain_hash(&self) -> [u32; 8] {
        core::array::from_fn(|i| self.register_final_values[18 + i].value)
    }

    /// State of the recursion chain that the proven program left in registers 26-29 (three
    /// counters, then the milestones): the second output of `RecursionChain::record`.
    #[must_use]
    pub fn recursion_chain_state(&self) -> [u32; RECURSION_CHAIN_REGISTER_WORDS] {
        core::array::from_fn(|i| self.register_final_values[26 + i].value)
    }

    /// Full NDS word stream for an unrolled (multi-circuit) proof: the setup
    /// caps prefix followed by [`Self::flatten_for_verification`]. This is the
    /// exact stream the `fsv_unrolled_*` verifiers consume.
    ///
    /// `flattened_setup_caps` are the per-circuit setup caps as flattened words
    /// (`MerkleTreeCap::flatten_single`), in ascending circuit-family order.
    pub fn build_unrolled_stream<'a>(
        &self,
        flattened_setup_caps: impl Iterator<Item = &'a [u32]>,
        blake: BlakeMode,
    ) -> Vec<u32> {
        let mut stream: Vec<u32> = flattened_setup_caps.flatten().copied().collect();
        stream.extend(self.flatten_for_verification(blake));
        stream
    }

    /// Full NDS word stream for a unified (single-circuit) proof: the setup cap
    /// prefix followed by [`Self::flatten_unified_for_verification`]. This is
    /// the exact stream the `fsv_unified_*` verifiers consume.
    pub fn build_unified_stream<'a>(
        &self,
        flattened_setup_caps: impl Iterator<Item = &'a [u32]>,
        blake: BlakeMode,
    ) -> Vec<u32> {
        let mut stream: Vec<u32> = flattened_setup_caps.flatten().copied().collect();
        stream.extend(self.flatten_unified_for_verification(blake));
        stream
    }

    /// The proof's ND words for a verifier program built with `blake`
    /// (every inner proof's WHIR openings are laid out for that build:
    /// `verifier_common::gkr::flatten::flatten_gkr_proof_for_nds`).
    pub fn flatten_for_verification(&self, blake: BlakeMode) -> Vec<u32> {
        let mut responses = Vec::with_capacity(32 + 32 * 2);

        assert_eq!(self.register_final_values.len(), 32);
        // registers
        for final_values in self.register_final_values.iter() {
            responses.push(final_values.value);
            let (low, high) = split_timestamp(final_values.last_access_timestamp);
            responses.push(low);
            responses.push(high);
        }

        {
            responses.push(self.final_pc);
            let (low, high) = split_timestamp(self.final_timestamp);
            responses.push(low);
            responses.push(high);
        }

        // then we need external challenges
        let ext_challenges = self
            .riscv_proofs
            .values()
            .flatten()
            .next()
            .map(|proof| proof.external_challenges)
            .expect("external challenges from one of the proofs");
        ext_challenges.flatten_into_buffer(&mut responses);

        const RISC_V_CIRCUIT_TYPES: &[u8] = &[
            ADD_SUB_LUI_AUIPC_MOP_CIRCUIT_FAMILY_IDX,
            JUMP_BRANCH_SLT_CIRCUIT_FAMILY_IDX,
            SHIFT_BINARY_CIRCUIT_FAMILY_IDX,
            MUL_DIV_CIRCUIT_FAMILY_IDX,
            LOAD_STORE_WORD_ONLY_CIRCUIT_FAMILY_IDX,
            LOAD_STORE_SUBWORD_ONLY_CIRCUIT_FAMILY_IDX,
        ];

        // risc-v proofs
        for k in RISC_V_CIRCUIT_TYPES.iter() {
            if let Some(compiled_circuit) = self.compiled_riscv_circuits.get(&(*k as u32)) {
                // such setup is present, so we must at least say "0 proofs"
                let k = *k as u32;
                if let Some(proofs) = self.riscv_proofs.get(&k) {
                    responses.push(proofs.len() as u32);
                    for proof in proofs.iter() {
                        responses.extend(
                            ::verifier_common::gkr::flatten::flatten_gkr_proof_for_nds(
                                proof,
                                compiled_circuit,
                                blake,
                            ),
                        );
                    }
                } else {
                    responses.push(0u32);
                }
            } else {
                // we skip it entirely
            }
        }

        if !self.inits_and_teardown_proofs.is_empty() {
            responses.push(self.inits_and_teardown_proofs.len() as u32);
            let compiled_circuit = &self
                .inits_and_teardowns_circuit
                .as_ref()
                .expect("compiled inits and teardowns");
            for proof in self.inits_and_teardown_proofs.iter() {
                responses.extend(::verifier_common::gkr::flatten::flatten_gkr_proof_for_nds(
                    proof,
                    compiled_circuit,
                    blake,
                ));
            }
        } else {
            responses.push(0u32);
        }

        // delegation proofs - we always flatten ALL of them
        for k in DELEGATION_TYPES.iter() {
            if let Some(proofs) = self.delegation_proofs.get(k) {
                responses.push(proofs.len() as u32);
                let compiled_circuit = &self.compiled_delegation_circuits[k];
                for proof in proofs.iter() {
                    responses.extend(::verifier_common::gkr::flatten::flatten_gkr_proof_for_nds(
                        proof,
                        compiled_circuit,
                        blake,
                    ));
                }
            } else {
                responses.push(0u32);
            }
        }

        responses.push(self.pow_challenge as u32);
        responses.push((self.pow_challenge >> 32) as u32);

        if let Some(preimage) = self.recursion_chain_preimage {
            responses.extend(preimage.into_iter().flatten());
        }

        responses
    }

    /// Flattens a unified-circuit `ProgramProof` into the NDS word stream the FSV consumes.
    ///
    /// NOTE: the setup (verification-key) cap is **not** included — the caller must prepend it
    /// (the verifier reads it first via `read_setup_cap`). This mirrors `flatten_for_verification`
    /// for the unrolled path. Passing this stream to the verifier without the prepended setup
    /// cap is malformed.
    /// [`Self::flatten_for_verification`] of a unified proof.
    pub fn flatten_unified_for_verification(&self, blake: BlakeMode) -> Vec<u32> {
        let mut responses = Vec::with_capacity(32 + 32 * 2);

        assert_eq!(self.register_final_values.len(), 32);
        // registers
        for final_values in self.register_final_values.iter() {
            responses.push(final_values.value);
            let (low, high) = split_timestamp(final_values.last_access_timestamp);
            responses.push(low);
            responses.push(high);
        }

        // final PC and timestamp
        {
            responses.push(self.final_pc);
            let (low, high) = split_timestamp(self.final_timestamp);
            responses.push(low);
            responses.push(high);
        }

        let k = REDUCED_MACHINE_CIRCUIT_FAMILY_IDX as u32;
        let reduced_machine_proofs = self
            .riscv_proofs
            .get(&k)
            .expect("unified ProgramProof must contain reduced-machine proofs");
        assert!(
            !reduced_machine_proofs.is_empty(),
            "unified ProgramProof must contain at least one reduced-machine proof"
        );

        // external challenges (drawn once, taken from one of the proofs)
        let ext_challenges = reduced_machine_proofs[0].external_challenges;
        ext_challenges.flatten_into_buffer(&mut responses);

        // single reduced-machine family: count, then the extra `num_it_circuits` word,
        // then the per-instance proofs.
        responses.push(reduced_machine_proofs.len() as u32);
        let num_it_circuits = self
            .num_it_circuits
            .expect("unified ProgramProof must set num_it_circuits");
        responses.push(num_it_circuits);
        let compiled_circuit = &self.compiled_riscv_circuits[&k];
        for proof in reduced_machine_proofs.iter() {
            responses.extend(::verifier_common::gkr::flatten::flatten_gkr_proof_for_nds(
                proof,
                compiled_circuit,
                blake,
            ));
        }

        // NOTE: no separate inits/teardowns circuit — folded into the unified circuit.

        // delegation proofs. The unified statement reads a count word for EVERY delegation
        // type unconditionally, so absent types must contribute an explicit 0 (mirroring
        // `flatten_for_verification`) — skipping them would misalign the whole stream for
        // proofs that don't carry all delegation circuits.
        for k in DELEGATION_TYPES.iter() {
            if let Some(compiled_circuit) = self.compiled_delegation_circuits.get(k) {
                if let Some(proofs) = self.delegation_proofs.get(k) {
                    responses.push(proofs.len() as u32);
                    for proof in proofs.iter() {
                        responses.extend(
                            ::verifier_common::gkr::flatten::flatten_gkr_proof_for_nds(
                                proof,
                                compiled_circuit,
                                blake,
                            ),
                        );
                    }
                } else {
                    responses.push(0u32);
                }
            } else {
                responses.push(0u32);
            }
        }

        responses.push(self.pow_challenge as u32);
        responses.push((self.pow_challenge >> 32) as u32);

        if let Some(preimage) = self.recursion_chain_preimage {
            responses.extend(preimage.into_iter().flatten());
        }

        responses
    }
}

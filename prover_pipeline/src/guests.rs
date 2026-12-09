//! Selected guests and the inputs whose executions recursion proves.

use super::{
    compression_stage, guest_exit, CompressionProfile, CompressionRole, ProofTarget, SetupMachine,
};
use full_statement_verifier::host_utils::cost_model::estimate_verifier_cycles_for;
use full_statement_verifier::host_utils::{fsv_stream, load_fsv, FsvDigest, VerifiedFsvProgram};
use full_statement_verifier::program_proof::ProgramProof;
use prover::definitions::SoundnessMode;
use setups::Setups;
use std::collections::HashMap;
use verifier_common::fsv_binaries::{BlakeMode, FsvDescriptor, FsvExit, FsvProfile, FsvProgram};

/// Loaded once, before backend initialization. Unused guests remain absent.
pub(super) struct FsvPrograms {
    unrolled_base: Option<VerifiedFsvProgram>,
    unrolled_recursion: Option<VerifiedFsvProgram>,
    bridge_base: Option<VerifiedFsvProgram>,
    bridge_recursion: Option<VerifiedFsvProgram>,
    unified: Option<VerifiedFsvProgram>,
    /// The Standard special-opcodes unified verifier used by the first compression layer.
    compression_first: Option<VerifiedFsvProgram>,
    /// Every later compression layer verifies Compression proofs (`FsvProfile::Compression`).
    compression_step: Option<VerifiedFsvProgram>,
    /// How `compression_step` exits; every other guest has the plain exit.
    compression_exit: FsvExit,
    /// The mode's last compression statement linked for the L1 wrap ROM.
    pub(super) compression_wrap: Option<VerifiedFsvProgram>,
    exit_pcs: HashMap<FsvDigest, u32>,
}

impl FsvPrograms {
    /// `compression_exit` selects the build of the repeatable compression guest. Panics if no
    /// such guest is built for the mode: `ProgramProverConfig::validate` rules that out.
    pub(super) fn load(
        target: ProofTarget,
        soundness_mode: SoundnessMode,
        compression_exit: FsvExit,
    ) -> Self {
        let recursion = target != ProofTarget::Base;
        let unified = target >= ProofTarget::RecursionUnified;
        let compression = target >= ProofTarget::Compression;
        let mut exit_pcs = HashMap::new();
        let mut load = |needed: bool, program, profile, blake| {
            needed.then(|| {
                let guest = load_fsv(&FsvDescriptor {
                    profile,
                    exit: guest_exit(profile, compression_exit),
                    ..FsvDescriptor::new(soundness_mode, program, blake)
                });
                exit_pcs
                    .entry(guest.digest())
                    .or_insert_with(|| setups::program_setups::find_binary_exit_point(guest.bin()));
                guest
            })
        };
        let standard = FsvProfile::Standard;
        let first = compression_stage(CompressionRole::First, CompressionProfile::Step);
        let recurrent = compression_stage(CompressionRole::Recurrent, CompressionProfile::Step);
        Self {
            unrolled_base: load(
                recursion,
                FsvProgram::UnrolledBaseLayer,
                standard,
                BlakeMode::Compression,
            ),
            unrolled_recursion: load(
                recursion,
                FsvProgram::UnrolledRecursionLayer,
                standard,
                BlakeMode::Compression,
            ),
            bridge_base: load(
                unified,
                FsvProgram::UnrolledBaseLayer,
                standard,
                BlakeMode::Compression,
            ),
            bridge_recursion: load(
                unified,
                FsvProgram::UnrolledRecursionLayer,
                standard,
                BlakeMode::Compression,
            ),
            unified: load(
                unified,
                FsvProgram::UnifiedRecursionLayer,
                standard,
                BlakeMode::Compression,
            ),
            compression_first: load(
                compression,
                first.program,
                first.fsv_profile,
                BlakeMode::BlakeSpecialOpcodes,
            ),
            compression_step: load(
                compression,
                recurrent.program,
                recurrent.fsv_profile,
                BlakeMode::BlakeSpecialOpcodes,
            ),
            compression_wrap: load(
                target == ProofTarget::L1,
                FsvProgram::UnifiedRecursionLayer,
                FsvProfile::L1Wrap,
                BlakeMode::BlakeSpecialOpcodes,
            ),
            compression_exit,
            exit_pcs,
        }
    }

    /// How the guest of a compression layer exits.
    pub(super) fn compression_exit(&self, role: CompressionRole) -> FsvExit {
        guest_exit(
            compression_stage(role, CompressionProfile::Step).fsv_profile,
            self.compression_exit,
        )
    }

    pub(super) fn compression_program(&self, role: CompressionRole) -> (&[u32], &[u32]) {
        let guest = match role {
            CompressionRole::First => &self.compression_first,
            CompressionRole::Recurrent => &self.compression_step,
        }
        .as_ref()
        .expect("compression guest was not loaded for this target");
        (guest.bin(), guest.text())
    }

    /// The words of a chain program: a selected guest, or a compression program.
    pub(super) fn words(
        &self,
        program: FsvProgram,
        profile: FsvProfile,
        machine: SetupMachine,
    ) -> (&[u32], &[u32]) {
        let guest = self.chain_program(program, profile, machine);
        (guest.bin(), guest.text())
    }

    pub(super) fn words_with_exit_pc(
        &self,
        program: FsvProgram,
        profile: FsvProfile,
        machine: SetupMachine,
    ) -> (&[u32], &[u32], u32) {
        let guest = self.chain_program(program, profile, machine);
        (guest.bin(), guest.text(), self.exit_pcs[&guest.digest()])
    }

    fn chain_program(
        &self,
        program: FsvProgram,
        profile: FsvProfile,
        machine: SetupMachine,
    ) -> &VerifiedFsvProgram {
        let compression = match (program, profile, machine) {
            (
                FsvProgram::UnifiedRecursionLayer,
                FsvProfile::Standard,
                SetupMachine::Compression(_),
            ) => &self.compression_first,
            (
                FsvProgram::UnifiedRecursionLayer,
                FsvProfile::Compression,
                SetupMachine::Compression(_),
            ) => &self.compression_step,
            (_, FsvProfile::Standard, _) => return self.get(program, machine),
            other => unreachable!("unsupported pipeline guest {other:?}"),
        };
        compression
            .as_ref()
            .expect("compression guest was not loaded for this target")
    }

    pub(super) fn get(&self, program: FsvProgram, machine: SetupMachine) -> &VerifiedFsvProgram {
        let guest = match (program, machine) {
            (FsvProgram::UnrolledBaseLayer, SetupMachine::UnrolledReduced) => &self.unrolled_base,
            (FsvProgram::UnrolledRecursionLayer, SetupMachine::UnrolledReduced) => {
                &self.unrolled_recursion
            }
            (FsvProgram::UnrolledBaseLayer, SetupMachine::Unified) => &self.bridge_base,
            (FsvProgram::UnrolledRecursionLayer, SetupMachine::Unified) => &self.bridge_recursion,
            (FsvProgram::UnifiedRecursionLayer, SetupMachine::Unified) => &self.unified,
            other => unreachable!("unsupported pipeline guest {other:?}"),
        };
        guest
            .as_ref()
            .expect("pipeline guest was not loaded for this target")
    }
}

/// Census estimate of the selected guest's cycles on `proof`.
pub(super) fn unrolled_verifier_cost(guest: &VerifiedFsvProgram, proof: &ProgramProof) -> u64 {
    estimate_verifier_cycles_for(proof, guest.descriptor())
        .unwrap_or_else(|error| panic!("cannot estimate selected verifier cycles: {error}"))
}

/// The ND words the selected guest reads for `proof`.
pub(super) fn fsv_input(
    guest: &VerifiedFsvProgram,
    setups: &Setups,
    proof: &ProgramProof,
) -> Vec<u32> {
    fsv_stream(setups, proof, guest.descriptor())
}

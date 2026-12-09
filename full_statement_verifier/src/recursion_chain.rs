use verifier_common::non_determinism_source::U32WordNonDeterminismSource;
use verifier_common::prover::definitions::SoundnessMode;
use verifier_common::transcript::Blake2sBufferingTranscript;

pub fn compute_end_params<'a, const REDUCED_ROUNDS: bool>(
    final_pc: u32,
    flattened_setup_caps: impl Iterator<Item = &'a [u32]>,
) -> [u32; 8] {
    let mut hasher = Blake2sBufferingTranscript::<REDUCED_ROUNDS>::new();
    let mut buffer = [0u32; 16];
    buffer[0] = final_pc;
    hasher.absorb(&buffer);
    for cap in flattened_setup_caps {
        hasher.absorb(cap);
    }
    hasher.finalize_reset().0
}

// Positions of a chain, as the diagram of the chains in `lib.rs` numbers them: the program at
// position `[N]` is recorded in element `N + 1` of the end parameters, after the base program.
// Every position is the one before it plus one, so they are the walk order of a chain without
// gaps: the pairs of `advance` (the lower position, then the upper one) rely on it.

/// `[0]`: the verifier of the unrolled proof of the base program, preprocessed as unrolled
/// circuits. It uses the Blake precompile, as every verifier of unrolled proofs.
const POS_UNROLLED_BASE: usize = 0;
/// `[1]`: the verifier of unrolled recursion proofs (of `[0]` and of itself), preprocessed as
/// unrolled circuits.
const POS_UNROLLED_RECURSION: usize = POS_UNROLLED_BASE + 1;
/// `[2]`: the first program of a chain that is preprocessed as the unified circuit. It is one
/// of three programs that exclude each other, all with the Blake precompile:
/// - the verifier of unrolled recursion proofs (a chain with unrolled layers);
/// - the verifier of the unrolled proof of the base program (a chain without them);
/// - the verifier of the unified proof of a base program that is preprocessed as unified.
const POS_BRIDGE: usize = POS_UNROLLED_RECURSION + 1;
/// `[3]`: the verifier of unified proofs that have Blake delegation (of `[2]` and of itself),
/// that uses the Blake precompile.
const POS_UNIFIED_RECURSION: usize = POS_BRIDGE + 1;
/// `[4]`: the verifier of unified proofs that have Blake delegation (of `[3]`), that uses
/// software Blake.
const POS_FIRST_COMPRESSION: usize = POS_UNIFIED_RECURSION + 1;
/// `[5]`: the verifier of unified proofs without delegation (of `[4]` and of itself), that uses
/// software Blake, preprocessed as the 2^23 circuit: LDE 8 for ethproofs soundcalc, LDE 4 for
/// the pessimistic conjecture.
const POS_COMPRESSION: usize = POS_FIRST_COMPRESSION + 1;
/// `[6]`: the same verifier, preprocessed as the 2^22 LDE 16 circuit of the final compression
/// step. Only the pessimistic conjecture has it.
const POS_FINAL_COMPRESSION: usize = POS_COMPRESSION + 1;

/// Number of positions. The program that is proven with the large field is not one of them:
/// its proof is verified on L1.
const NUM_POSITIONS: usize = POS_FINAL_COMPRESSION + 1;

/// Elements of the end parameters of a chain: the base program, then the positions.
pub const MAX_RECURSION_CHAIN_ELEMENTS: usize = NUM_POSITIONS + 1;

/// Number of words in the end parameters of a chain: the hash preimage that a verifier reads
/// from the non-determinism source. The state of the chain is not a part of it, it travels in
/// registers.
pub const RECURSION_CHAIN_PREIMAGE_U32_WORDS: usize = 8 * MAX_RECURSION_CHAIN_ELEMENTS;

const _: () = const {
    assert!(
        core::mem::size_of::<[[u32; 8]; MAX_RECURSION_CHAIN_ELEMENTS]>()
            == core::mem::size_of::<[u32; RECURSION_CHAIN_PREIMAGE_U32_WORDS]>()
    );
    assert!(
        core::mem::align_of::<[[u32; 8]; MAX_RECURSION_CHAIN_ELEMENTS]>()
            == core::mem::align_of::<[u32; RECURSION_CHAIN_PREIMAGE_U32_WORDS]>()
    );
};

/// Proofs of the compression program at `[5]` that a chain can have: one in the chain that goes
/// on to the final step, two in the chain that has no final step.
const MAX_COMPRESSION_PROOFS: u32 = 2;
/// Proofs at `[5]` of the chain that has the final step at `[6]`.
const COMPRESSION_PROOFS_BEFORE_FINAL_STEP: u32 = 1;

const MILESTONE_UNROLLED_BASE: u32 = 1 << 0;
const MILESTONE_BRIDGE: u32 = 1 << 1;
const MILESTONE_FIRST_COMPRESSION: u32 = 1 << 2;
const MILESTONE_FINAL_COMPRESSION: u32 = 1 << 3;

/// Which of the single-proof positions (`[0]`, `[2]`, `[4]`, `[6]`) of a chain are recorded.
/// A chain has exactly one proof of the program at such a position, because none of these
/// programs verifies its own proofs: `[0]` and `[2]` verify the proofs of a program that is
/// preprocessed for another machine, `[4]` verifies proofs with Blake delegation and has none
/// itself, `[6]` is verified by the L1 wrap only. So there is nothing to count, and not every
/// combination can happen: the listed ones are the states that the chains of the diagram in
/// `lib.rs` go through. The value is a set of `MILESTONE_*` bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[repr(u32)]
pub enum ChainMilestones {
    /// Only the base program.
    Base = 0,
    /// `[0]`: unrolled layers, no unified proof yet.
    Unrolled = MILESTONE_UNROLLED_BASE,
    /// `[2]`: a chain without unrolled layers that reached the unified machine.
    Unified = MILESTONE_BRIDGE,
    /// `[0]`, `[2]`: a chain with unrolled layers that reached the unified machine.
    UnrolledThenUnified = MILESTONE_UNROLLED_BASE | MILESTONE_BRIDGE,
    /// `[2]`, `[4]`: as `Unified`, in compression.
    Compression = MILESTONE_BRIDGE | MILESTONE_FIRST_COMPRESSION,
    /// `[0]`, `[2]`, `[4]`: as `UnrolledThenUnified`, in compression.
    UnrolledThenCompression =
        MILESTONE_UNROLLED_BASE | MILESTONE_BRIDGE | MILESTONE_FIRST_COMPRESSION,
    /// `[2]`, `[4]`, `[6]`: as `Compression`, after the final compression step.
    FinalCompression = MILESTONE_BRIDGE | MILESTONE_FIRST_COMPRESSION | MILESTONE_FINAL_COMPRESSION,
    /// `[0]`, `[2]`, `[4]`, `[6]`: as `UnrolledThenCompression`, after the final compression
    /// step.
    UnrolledThenFinalCompression = MILESTONE_UNROLLED_BASE
        | MILESTONE_BRIDGE
        | MILESTONE_FIRST_COMPRESSION
        | MILESTONE_FINAL_COMPRESSION,
}

impl ChainMilestones {
    const ALL: [Self; 8] = [
        Self::Base,
        Self::Unrolled,
        Self::Unified,
        Self::UnrolledThenUnified,
        Self::Compression,
        Self::UnrolledThenCompression,
        Self::FinalCompression,
        Self::UnrolledThenFinalCompression,
    ];

    /// Parses a register value. Any value that is not a state of a chain is rejected, in
    /// particular a set of bits that skips a position (`[4]` without `[2]`, `[6]` without
    /// `[4]`).
    #[must_use]
    pub const fn from_register_value(value: u32) -> Option<Self> {
        let mut i = 0;
        while i < Self::ALL.len() {
            if Self::ALL[i] as u32 == value {
                return Some(Self::ALL[i]);
            }
            i += 1;
        }
        None
    }

    #[must_use]
    pub const fn to_register_value(self) -> u32 {
        self as u32
    }

    /// The states of the chains that reach the L1 wrap of a soundness mode, by the diagram in
    /// `lib.rs`: the last tracked proof is the one of the final compression step at `[6]` for
    /// the pessimistic conjecture, and a compression proof at `[5]` for ethproofs soundcalc,
    /// that has no final step. Each mode has two states, of a chain without unrolled layers
    /// and of a chain with them, and the L1 verifier of the mode accepts nothing else.
    #[must_use]
    pub const fn permitted_on_l1(
        soundness_mode: SoundnessMode,
    ) -> &'static [Self; NUM_MILESTONES_PERMITTED_ON_L1] {
        match soundness_mode {
            SoundnessMode::PessimisticConjecture => {
                &[Self::FinalCompression, Self::UnrolledThenFinalCompression]
            }
            SoundnessMode::EthproofsSoundnessCalc => {
                &[Self::Compression, Self::UnrolledThenCompression]
            }
        }
    }

    /// Proofs at the single-proof positions: one for every recorded position.
    #[must_use]
    pub const fn num_proofs(self) -> u32 {
        (self as u32).count_ones()
    }

    const fn has(self, milestone: u32) -> bool {
        self as u32 & milestone != 0
    }

    /// The state after a record at the single-proof position of `milestone`. It must not be
    /// recorded yet, and the new set of positions must be a state of a chain again.
    fn with(self, milestone: u32) -> Self {
        assert!(!self.has(milestone));
        Self::from_register_value(self as u32 | milestone).expect("must be a state of our chains")
    }
}

/// Kind of the proof that a recursion statement has verified: all that a statement tells to
/// [`RecursionChain::advance`]. It is a property of the statement, there is nothing for the
/// guest that calls the statement to configure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifiedProof {
    /// A proof on unrolled circuits (not of the base program): the program is at `[0]` if it
    /// is the first one of the chain, and at `[1]` after that.
    Unrolled,
    /// A proof on the unified circuit that comes with Blake delegation proofs: the program is
    /// at `[2]` if it is the first such one of the chain, and at `[3]` after that.
    UnifiedWithDelegation,
    /// A proof on the 2^23 unified circuit without delegation proofs: the program is at `[4]`
    /// if it is the first such one of the chain, and at `[5]` after that.
    UnifiedWithoutDelegation,
    /// A proof on the 2^22 unified circuit of the final compression step: the program is at
    /// `[6]`.
    UnifiedWithoutDelegationFinalStep,
}

/// Positions that can have more than one proof, because their programs verify their own
/// proofs: `[1]`, `[3]` and `[5]`. These are the counters of a chain.
pub const RECURSION_CHAIN_COUNTERS: usize = 3;
const COUNTER_UNROLLED_RECURSION: usize = 0;
const COUNTER_UNIFIED_RECURSION: usize = 1;
const COUNTER_COMPRESSION: usize = 2;

/// Why a chain can not be continued with a proof, see [`RecursionChain::try_advance`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainAdvanceError {
    /// The chain has no base program.
    NoBaseProgram,
    /// The chain is already past the positions of this kind of proof.
    GoingBack,
    /// A position that has to be recorded before the one of this proof is not.
    SkippedPosition,
    /// The position of this proof, or the one before it, has more proofs than a chain can
    /// have there.
    TooManyProofs,
    /// The position of this proof holds another program.
    DifferentProgram,
}

/// Words of the state of a chain in registers, after the hash: the counters, then the
/// milestones.
pub const RECURSION_CHAIN_REGISTER_WORDS: usize = RECURSION_CHAIN_COUNTERS + 1;
const REGISTER_WORD_MILESTONES: usize = RECURSION_CHAIN_COUNTERS;

/// The first register of the state of a chain in the final state of a verifier program: the
/// state follows the 16 output words, that start at x10 and end with the hash of the chain.
pub const RECURSION_CHAIN_STATE_FIRST_REGISTER: usize = 10 + 16;
/// The register of the milestones: x29.
pub const RECURSION_CHAIN_MILESTONES_REGISTER: usize =
    RECURSION_CHAIN_STATE_FIRST_REGISTER + REGISTER_WORD_MILESTONES;
/// The register of the counter of the compression proofs at `[5]`: x28.
pub const RECURSION_CHAIN_COMPRESSION_COUNTER_REGISTER: usize =
    RECURSION_CHAIN_STATE_FIRST_REGISTER + COUNTER_COMPRESSION;

/// Proofs of the compression program at `[5]` in a chain that reaches the L1 wrap of a
/// soundness mode, by the diagram in `lib.rs`: one before the final step of the pessimistic
/// conjecture, two for ethproofs soundcalc.
///
/// The milestones of ethproofs soundcalc do not tell this number: they are the same from the
/// first compression proof at `[4]` on. The ones of the pessimistic conjecture do, as the
/// final step is only recorded over exactly one proof at `[5]`.
#[must_use]
pub const fn compression_proofs_on_l1(soundness_mode: SoundnessMode) -> u32 {
    match soundness_mode {
        SoundnessMode::PessimisticConjecture => COMPRESSION_PROOFS_BEFORE_FINAL_STEP,
        SoundnessMode::EthproofsSoundnessCalc => MAX_COMPRESSION_PROOFS,
    }
}

/// Number of states that [`ChainMilestones::permitted_on_l1`] lists for a soundness mode.
pub const NUM_MILESTONES_PERMITTED_ON_L1: usize = 2;

/// The most recursion layers of a chain that the L1 verifier accepts. A layer is a proof of a
/// verifier program, so these are the proofs at all the positions of the chain: neither the
/// proof of the base program nor the L1 wrap is counted. The chains of the pipeline are far
/// below this bound, that is a first assumption and not a property of the proof system.
pub const MAX_RECURSION_LAYERS_ON_L1: u32 = 16;

/// Why the L1 verifier of a soundness mode rejects the state of a chain, see
/// [`check_chain_state_on_l1`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum L1ChainStateError {
    /// The milestones are not the ones of a chain that reaches the L1 wrap of the mode.
    MilestonesNotPermitted,
    /// The chain does not have the [`compression_proofs_on_l1`] of the mode at `[5]`.
    WrongNumberOfCompressionProofs,
    /// The chain has more than [`MAX_RECURSION_LAYERS_ON_L1`] recursion layers.
    TooManyRecursionLayers,
}

/// The check of the L1 verifier of a soundness mode over the state of the chain that the proof
/// of the L1 wrap ends with (registers x26-x29): the milestones are one of
/// [`ChainMilestones::permitted_on_l1`], the chain has [`compression_proofs_on_l1`] proofs at
/// `[5]`, and at most [`MAX_RECURSION_LAYERS_ON_L1`] recursion layers. Returns the number of
/// the layers.
///
/// The generated EVM verifier performs the same check. The state itself is trusted to be one
/// that [`RecursionChain::advance`] produces, as the L1 wrap guest computed it.
pub const fn check_chain_state_on_l1(
    soundness_mode: SoundnessMode,
    state: &[u32; RECURSION_CHAIN_REGISTER_WORDS],
) -> Result<u32, L1ChainStateError> {
    let permitted = ChainMilestones::permitted_on_l1(soundness_mode);
    let mut milestones = None;
    let mut i = 0;
    while i < permitted.len() {
        if permitted[i].to_register_value() == state[REGISTER_WORD_MILESTONES] {
            milestones = Some(permitted[i]);
        }
        i += 1;
    }
    let Some(milestones) = milestones else {
        return Err(L1ChainStateError::MilestonesNotPermitted);
    };
    if state[COUNTER_COMPRESSION] != compression_proofs_on_l1(soundness_mode) {
        return Err(L1ChainStateError::WrongNumberOfCompressionProofs);
    }

    // the counters are any u32 values here, so sum them without an overflow
    let mut layers = milestones.num_proofs() as u64;
    let mut i = 0;
    while i < RECURSION_CHAIN_COUNTERS {
        layers += state[i] as u64;
        i += 1;
    }
    if layers > MAX_RECURSION_LAYERS_ON_L1 as u64 {
        return Err(L1ChainStateError::TooManyRecursionLayers);
    }

    Ok(layers as u32)
}

/// The single-proof positions with their milestones, and the repeatable ones with their
/// counters: together they are all the positions.
const SINGLE_PROOF_POSITIONS: [(usize, u32); 4] = [
    (POS_UNROLLED_BASE, MILESTONE_UNROLLED_BASE),
    (POS_BRIDGE, MILESTONE_BRIDGE),
    (POS_FIRST_COMPRESSION, MILESTONE_FIRST_COMPRESSION),
    (POS_FINAL_COMPRESSION, MILESTONE_FINAL_COMPRESSION),
];
const REPEATABLE_POSITIONS: [(usize, usize); RECURSION_CHAIN_COUNTERS] = [
    (POS_UNROLLED_RECURSION, COUNTER_UNROLLED_RECURSION),
    (POS_UNIFIED_RECURSION, COUNTER_UNIFIED_RECURSION),
    (POS_COMPRESSION, COUNTER_COMPRESSION),
];

const _: () = const {
    assert!(SINGLE_PROOF_POSITIONS.len() + REPEATABLE_POSITIONS.len() == NUM_POSITIONS);
};

/// Recursion chain tracker: the end parameters of the base program and of the program at
/// every position of the diagram in `lib.rs`, and how far along the diagram the chain is.
/// The only way to continue a chain is [`Self::advance`], that walks the diagram: positions
/// are never revisited, and the only ones that a chain can skip are the unrolled ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[repr(C)]
pub struct RecursionChain<const REDUCED_ROUNDS: bool> {
    end_params: [[u32; 8]; MAX_RECURSION_CHAIN_ELEMENTS],
    /// Proofs of the programs at the repeatable positions.
    counters: [u32; RECURSION_CHAIN_COUNTERS],
    /// The single-proof positions that are recorded.
    milestones: ChainMilestones,
}

const _: () = const {
    assert!(
        core::mem::size_of::<RecursionChain<true>>()
            == (RECURSION_CHAIN_PREIMAGE_U32_WORDS + RECURSION_CHAIN_REGISTER_WORDS)
                * core::mem::size_of::<u32>()
    );
};

impl<const REDUCED_ROUNDS: bool> RecursionChain<REDUCED_ROUNDS> {
    fn end_params_as_u32_array(&self) -> &[u32; RECURSION_CHAIN_PREIMAGE_U32_WORDS] {
        // Safety: we checked alignments and sizes at compile time, and an array of arrays
        // of u32 is a bag of u32s in nature
        unsafe { core::mem::transmute(&self.end_params) }
    }

    fn end_params_as_u32_array_mut(&mut self) -> &mut [u32; RECURSION_CHAIN_PREIMAGE_U32_WORDS] {
        // Safety: we checked alignments and sizes at compile time, and an array of arrays
        // of u32 is a bag of u32s in nature
        unsafe { core::mem::transmute(&mut self.end_params) }
    }

    #[inline(always)]
    fn empty() -> Self {
        Self {
            end_params: [[0u32; 8]; MAX_RECURSION_CHAIN_ELEMENTS],
            counters: [0u32; RECURSION_CHAIN_COUNTERS],
            milestones: ChainMilestones::Base,
        }
    }

    #[must_use]
    pub fn begin(base_end_params: &[u32; 8]) -> Self {
        let mut new = Self::empty();
        new.end_params[0] = *base_end_params;

        new
    }

    /// Continue a chain with the program whose proof was just verified. The caller names the
    /// kind of that proof, and the position follows from the state of the chain: the lower
    /// position of the pair of that kind for the first such proof, the upper one for the
    /// next ones.
    ///
    /// The walk is the diagram in `lib.rs`, anything else is a panic:
    /// - a kind that the chain is already past is rejected (no going back);
    /// - `[1]` only after `[0]`, and `[3]` only after `[2]`: this is the pair rule;
    /// - `[4]` only after at least one proof at `[3]`;
    /// - at most two proofs at `[5]`;
    /// - `[6]` only after exactly one proof at `[5]`.
    #[inline(always)]
    pub fn advance(&mut self, verified_proof: VerifiedProof, end_params: &[u32; 8]) {
        assert!(self.try_advance(verified_proof, end_params).is_ok());
    }

    /// [`Self::advance`] that reports a step outside of the diagram instead of panicking, for
    /// the hosts that walk a chain they do not trust. The chain is not changed on an error.
    #[inline(always)]
    pub fn try_advance(
        &mut self,
        verified_proof: VerifiedProof,
        end_params: &[u32; 8],
    ) -> Result<(), ChainAdvanceError> {
        // "base" is filled (non-zero)
        if self.end_params[0].iter().all(|el| *el == 0) {
            return Err(ChainAdvanceError::NoBaseProgram);
        }

        match verified_proof {
            VerifiedProof::Unrolled => {
                // no unrolled proofs once the chain is on the unified machine
                if self.milestones.has(MILESTONE_BRIDGE) {
                    return Err(ChainAdvanceError::GoingBack);
                }
                if self.milestones.has(MILESTONE_UNROLLED_BASE) {
                    self.record_repeatable(
                        POS_UNROLLED_RECURSION,
                        COUNTER_UNROLLED_RECURSION,
                        end_params,
                    )
                } else {
                    self.record_single(POS_UNROLLED_BASE, MILESTONE_UNROLLED_BASE, end_params);
                    Ok(())
                }
            }
            VerifiedProof::UnifiedWithDelegation => {
                // no proofs with delegation once compression started
                if self.milestones.has(MILESTONE_FIRST_COMPRESSION) {
                    return Err(ChainAdvanceError::GoingBack);
                }
                if self.milestones.has(MILESTONE_BRIDGE) {
                    self.record_repeatable(
                        POS_UNIFIED_RECURSION,
                        COUNTER_UNIFIED_RECURSION,
                        end_params,
                    )
                } else {
                    self.record_single(POS_BRIDGE, MILESTONE_BRIDGE, end_params);
                    Ok(())
                }
            }
            VerifiedProof::UnifiedWithoutDelegation => {
                // nothing but the L1 wrap after the final step
                if self.milestones.has(MILESTONE_FINAL_COMPRESSION) {
                    return Err(ChainAdvanceError::GoingBack);
                }
                if self.milestones.has(MILESTONE_FIRST_COMPRESSION) {
                    if self.counters[COUNTER_COMPRESSION] >= MAX_COMPRESSION_PROOFS {
                        return Err(ChainAdvanceError::TooManyProofs);
                    }
                    self.record_repeatable(POS_COMPRESSION, COUNTER_COMPRESSION, end_params)
                } else {
                    // compression starts from a proof of the unified recursion program, that
                    // is itself after the bridge
                    if self.counters[COUNTER_UNIFIED_RECURSION] == 0 {
                        return Err(ChainAdvanceError::SkippedPosition);
                    }
                    self.record_single(
                        POS_FIRST_COMPRESSION,
                        MILESTONE_FIRST_COMPRESSION,
                        end_params,
                    );
                    Ok(())
                }
            }
            VerifiedProof::UnifiedWithoutDelegationFinalStep => {
                // one proof of the final step
                if self.milestones.has(MILESTONE_FINAL_COMPRESSION) {
                    return Err(ChainAdvanceError::TooManyProofs);
                }
                // and it is over exactly one proof at `[5]`, that also means that `[4]` is
                // recorded
                if self.counters[COUNTER_COMPRESSION] < COMPRESSION_PROOFS_BEFORE_FINAL_STEP {
                    return Err(ChainAdvanceError::SkippedPosition);
                }
                if self.counters[COUNTER_COMPRESSION] > COMPRESSION_PROOFS_BEFORE_FINAL_STEP {
                    return Err(ChainAdvanceError::TooManyProofs);
                }
                self.record_single(
                    POS_FINAL_COMPRESSION,
                    MILESTONE_FINAL_COMPRESSION,
                    end_params,
                );
                Ok(())
            }
        }
    }

    /// The one record of a single-proof position: the caller checked that it is not recorded
    /// yet, and [`ChainMilestones::with`] checks it again.
    #[inline(always)]
    fn record_single(&mut self, position: usize, milestone: u32, end_params: &[u32; 8]) {
        self.milestones = self.milestones.with(milestone);
        self.end_params[position + 1] = *end_params;
    }

    /// A record of a repeatable position: the first one writes the end parameters, the next
    /// ones must be of the same program.
    #[inline(always)]
    fn record_repeatable(
        &mut self,
        position: usize,
        counter: usize,
        end_params: &[u32; 8],
    ) -> Result<(), ChainAdvanceError> {
        let Some(new_count) = self.counters[counter].checked_add(1) else {
            return Err(ChainAdvanceError::TooManyProofs);
        };
        if self.counters[counter] == 0 {
            self.end_params[position + 1] = *end_params;
        } else {
            // manually unrolled to avoid memcmp
            let mut equal = true;
            for i in 0..8 {
                equal &= self.end_params[position + 1][i] == end_params[i];
            }
            if !equal {
                return Err(ChainAdvanceError::DifferentProgram);
            }
        }
        self.counters[counter] = new_count;

        Ok(())
    }

    /// A state that [`Self::advance`] can reach: the counters agree with the milestones, and
    /// a position that was never recorded has an all-zero record.
    fn assert_is_self_consistent(&self) {
        let milestones = self.milestones;
        // [1] only after [0]
        if self.counters[COUNTER_UNROLLED_RECURSION] != 0 {
            assert!(milestones.has(MILESTONE_UNROLLED_BASE));
        }
        // [3] only after [2], and [4] only after [3]
        if self.counters[COUNTER_UNIFIED_RECURSION] != 0 {
            assert!(milestones.has(MILESTONE_BRIDGE));
        }
        if milestones.has(MILESTONE_FIRST_COMPRESSION) {
            assert!(self.counters[COUNTER_UNIFIED_RECURSION] != 0);
        }
        // [5] only after [4], and [6] only after [5]
        if self.counters[COUNTER_COMPRESSION] != 0 {
            assert!(milestones.has(MILESTONE_FIRST_COMPRESSION));
        }
        assert!(self.counters[COUNTER_COMPRESSION] <= MAX_COMPRESSION_PROOFS);
        if milestones.has(MILESTONE_FINAL_COMPRESSION) {
            assert!(self.counters[COUNTER_COMPRESSION] == COMPRESSION_PROOFS_BEFORE_FINAL_STEP);
        }

        for (position, milestone) in SINGLE_PROOF_POSITIONS {
            if !milestones.has(milestone) {
                self.assert_position_is_empty(position);
            }
        }
        for (position, counter) in REPEATABLE_POSITIONS {
            if self.counters[counter] == 0 {
                self.assert_position_is_empty(position);
            }
        }
    }

    fn assert_position_is_empty(&self, position: usize) {
        // manually unrolled to avoid memcmp
        let mut any_set = 0u32;
        for i in 0..8 {
            any_set |= self.end_params[position + 1][i];
        }
        assert!(any_set == 0);
    }

    /// Hash of the end parameters, and the state of the chain: the values that a verifier
    /// places into the output registers. The state is the counters, then the milestones.
    #[must_use]
    pub fn record(&self) -> ([u32; 8], [u32; RECURSION_CHAIN_REGISTER_WORDS]) {
        // NOTE: Transcript is indistinguishable from blake for a single call
        let mut hasher = Blake2sBufferingTranscript::<REDUCED_ROUNDS>::new();
        hasher.absorb(self.end_params_as_u32_array());
        let params_hash = hasher.finalize_reset().0;

        let mut state = [0u32; RECURSION_CHAIN_REGISTER_WORDS];
        state[..RECURSION_CHAIN_COUNTERS].copy_from_slice(&self.counters);
        state[REGISTER_WORD_MILESTONES] = self.milestones.to_register_value();

        (params_hash, state)
    }

    /// End parameters per element of the chain: the base program, then the positions.
    #[must_use]
    pub fn end_params(&self) -> &[[u32; 8]; MAX_RECURSION_CHAIN_ELEMENTS] {
        &self.end_params
    }

    #[must_use]
    pub fn preimage_for_verifier(&self) -> &[u32; RECURSION_CHAIN_PREIMAGE_U32_WORDS] {
        self.end_params_as_u32_array()
    }

    /// Reads the end parameters of a chain from the non-determinism source, and takes its
    /// state from the register values of the proof. The end parameters are NOT authenticated
    /// here: the caller compares their hash with the registers of the proof.
    /// The milestones word is parsed with validation, and the chain as a whole is checked
    /// for self-consistency, see [`Self::assert_is_self_consistent`].
    #[must_use]
    pub fn from_non_determinism_source_and_register_state<I: U32WordNonDeterminismSource>(
        source: &mut I,
        state: &[u32; RECURSION_CHAIN_REGISTER_WORDS],
    ) -> Self {
        let mut new = Self::empty();
        for dst in new.end_params_as_u32_array_mut() {
            *dst = source.read_word();
        }
        new.counters
            .copy_from_slice(&state[..RECURSION_CHAIN_COUNTERS]);
        new.milestones = ChainMilestones::from_register_value(state[REGISTER_WORD_MILESTONES])
            .expect("must be a state of our chains");

        new.assert_is_self_consistent();

        new
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Chain = RecursionChain<true>;

    struct Words(std::vec::IntoIter<u32>);

    impl U32WordNonDeterminismSource for Words {
        fn read_word(&mut self) -> u32 {
            self.0.next().expect("the preimage is long enough")
        }
    }

    // programs of the diagram, by the tag that their end parameters are made of
    const BASE: u32 = 100;
    const UNROLLED_BASE: u32 = 1;
    const UNROLLED_RECURSION: u32 = 2;
    const BRIDGE: u32 = 3;
    const UNIFIED_RECURSION: u32 = 4;
    const FIRST_COMPRESSION: u32 = 5;
    const COMPRESSION: u32 = 6;
    const FINAL_COMPRESSION: u32 = 7;

    fn end_params(program: u32) -> [u32; 8] {
        [program; 8]
    }

    /// The kind of statement that verifies a proof of the program.
    fn proof_kind(program: u32) -> VerifiedProof {
        match program {
            UNROLLED_BASE | UNROLLED_RECURSION => VerifiedProof::Unrolled,
            BRIDGE | UNIFIED_RECURSION => VerifiedProof::UnifiedWithDelegation,
            FIRST_COMPRESSION | COMPRESSION => VerifiedProof::UnifiedWithoutDelegation,
            FINAL_COMPRESSION => VerifiedProof::UnifiedWithoutDelegationFinalStep,
            _ => unreachable!(),
        }
    }

    /// What a verifier does with the chain of the proof that it verifies: the chain goes
    /// through the registers and the non-determinism source.
    fn through_registers(chain: &Chain) -> Chain {
        let (hash, state) = chain.record();
        let mut source = Words(chain.preimage_for_verifier().to_vec().into_iter());
        let parsed = Chain::from_non_determinism_source_and_register_state(&mut source, &state);
        assert_eq!(parsed.record(), (hash, state));
        assert_eq!(&parsed, chain);

        parsed
    }

    /// Every program of the list is verified by the next proof of the chain, the last one by
    /// the verifier that outputs the chain.
    fn walk(programs: &[u32]) -> Chain {
        let mut chain = Chain::begin(&end_params(BASE));
        for program in programs {
            chain = through_registers(&chain);
            chain.advance(proof_kind(*program), &end_params(*program));
        }

        through_registers(&chain)
    }

    /// Programs of a chain of the diagram up to the L1 wrap, that verifies the last of them.
    fn diagram_chain(unrolled_layers: usize, unified_rounds: usize, final_step: bool) -> Vec<u32> {
        let mut programs = vec![];
        if unrolled_layers > 0 {
            programs.push(UNROLLED_BASE);
            programs.extend(core::iter::repeat_n(
                UNROLLED_RECURSION,
                unrolled_layers - 1,
            ));
        }
        programs.push(BRIDGE);
        programs.extend(core::iter::repeat_n(UNIFIED_RECURSION, unified_rounds));
        programs.push(FIRST_COMPRESSION);
        programs.push(COMPRESSION);
        programs.push(if final_step {
            FINAL_COMPRESSION
        } else {
            COMPRESSION
        });

        programs
    }

    #[test]
    fn chains_of_the_diagram() {
        for unrolled_layers in 0..4 {
            for unified_rounds in 1..4 {
                for final_step in [true, false] {
                    let programs = diagram_chain(unrolled_layers, unified_rounds, final_step);
                    let chain = walk(&programs);

                    // the table of counters under the diagram
                    let expected = [
                        (unrolled_layers > 0) as u32,
                        unrolled_layers.saturating_sub(1) as u32,
                        1,
                        unified_rounds as u32,
                        1,
                        if final_step { 1 } else { 2 },
                        final_step as u32,
                    ];

                    // every program is at its position, the rest is empty
                    let by_position = [
                        UNROLLED_BASE,
                        UNROLLED_RECURSION,
                        BRIDGE,
                        UNIFIED_RECURSION,
                        FIRST_COMPRESSION,
                        COMPRESSION,
                        FINAL_COMPRESSION,
                    ];
                    assert_eq!(chain.end_params()[0], end_params(BASE));
                    for (position, program) in by_position.into_iter().enumerate() {
                        let expected = if expected[position] != 0 {
                            end_params(program)
                        } else {
                            [0u32; 8]
                        };
                        assert_eq!(chain.end_params()[position + 1], expected);
                    }

                    // four words in registers: the counters of [1], [3], [5], the milestones
                    let (_, state) = chain.record();
                    let milestones = match (unrolled_layers > 0, final_step) {
                        (true, true) => ChainMilestones::UnrolledThenFinalCompression,
                        (true, false) => ChainMilestones::UnrolledThenCompression,
                        (false, true) => ChainMilestones::FinalCompression,
                        (false, false) => ChainMilestones::Compression,
                    };
                    assert_eq!(
                        state,
                        [
                            expected[POS_UNROLLED_RECURSION],
                            expected[POS_UNIFIED_RECURSION],
                            expected[POS_COMPRESSION],
                            milestones.to_register_value(),
                        ]
                    );
                }
            }
        }
    }

    #[test]
    fn chain_states_on_l1() {
        use SoundnessMode::{EthproofsSoundnessCalc, PessimisticConjecture};

        for unrolled_layers in 0..4 {
            for unified_rounds in 1..4 {
                for final_step in [true, false] {
                    let programs = diagram_chain(unrolled_layers, unified_rounds, final_step);
                    let (_, state) = walk(&programs).record();
                    // a chain with the final step is the one of the pessimistic conjecture,
                    // and only the verifier of its own mode accepts a chain
                    let (own, other) = if final_step {
                        (PessimisticConjecture, EthproofsSoundnessCalc)
                    } else {
                        (EthproofsSoundnessCalc, PessimisticConjecture)
                    };
                    assert_eq!(
                        check_chain_state_on_l1(own, &state),
                        Ok(programs.len() as u32)
                    );
                    assert_eq!(
                        check_chain_state_on_l1(other, &state),
                        Err(L1ChainStateError::MilestonesNotPermitted)
                    );
                }
            }
        }

        // no chain that stops before the L1 wrap of its mode is accepted
        for (mode, final_step) in [
            (PessimisticConjecture, true),
            (EthproofsSoundnessCalc, false),
        ] {
            let programs = diagram_chain(3, 2, final_step);
            for length in 0..programs.len() {
                let (_, state) = walk(&programs[..length]).record();
                assert!(check_chain_state_on_l1(mode, &state).is_err());
            }
        }
        // for ethproofs soundcalc only the counter tells the chains that stop in compression
        // from the full one: after [4], and after the first of the two proofs at [5]
        let programs = diagram_chain(0, 1, false);
        for missing in [1, 2] {
            let (_, state) = walk(&programs[..programs.len() - missing]).record();
            assert_eq!(
                state[REGISTER_WORD_MILESTONES],
                ChainMilestones::Compression.to_register_value()
            );
            assert_eq!(
                check_chain_state_on_l1(EthproofsSoundnessCalc, &state),
                Err(L1ChainStateError::WrongNumberOfCompressionProofs)
            );
        }

        // the permitted states of the two modes do not intersect
        for milestones in ChainMilestones::permitted_on_l1(PessimisticConjecture) {
            assert!(!ChainMilestones::permitted_on_l1(EthproofsSoundnessCalc).contains(milestones));
        }

        // the depth is the proofs at all the positions: here 4 of the milestones and the
        // counters of [1], [3] and [5]
        let milestones = ChainMilestones::UnrolledThenFinalCompression.to_register_value();
        let at_the_bound = [3, MAX_RECURSION_LAYERS_ON_L1 - 4 - 3 - 1, 1, milestones];
        assert_eq!(
            check_chain_state_on_l1(PessimisticConjecture, &at_the_bound),
            Ok(MAX_RECURSION_LAYERS_ON_L1)
        );
        for counter in 0..RECURSION_CHAIN_COUNTERS {
            // the counter of [5] is pinned, the other ones only add to the depth
            let expected = if counter == COUNTER_COMPRESSION {
                L1ChainStateError::WrongNumberOfCompressionProofs
            } else {
                L1ChainStateError::TooManyRecursionLayers
            };
            let mut above = at_the_bound;
            above[counter] += 1;
            assert_eq!(
                check_chain_state_on_l1(PessimisticConjecture, &above),
                Err(expected)
            );
            above[counter] = u32::MAX;
            assert_eq!(
                check_chain_state_on_l1(PessimisticConjecture, &above),
                Err(expected)
            );
        }
    }

    #[test]
    fn chains_that_stop_early() {
        // every prefix of a chain of the diagram is a chain too
        let programs = diagram_chain(3, 2, true);
        for length in 0..programs.len() {
            walk(&programs[..length]);
        }
    }

    #[test]
    fn milestones_parsing() {
        let valid = [
            0b0000, 0b0001, 0b0010, 0b0011, 0b0110, 0b0111, 0b1110, 0b1111,
        ];
        for value in 0..64u32 {
            let parsed = ChainMilestones::from_register_value(value);
            assert_eq!(parsed.is_some(), valid.contains(&value), "{value:#b}");
            if let Some(parsed) = parsed {
                assert_eq!(parsed.to_register_value(), value);
            }
        }
        assert!(ChainMilestones::from_register_value(u32::MAX).is_none());
    }

    /// Whether the last step of the walk is rejected; the steps before it must be fine.
    fn rejected(programs: &[u32]) -> bool {
        if let Some((_, before)) = programs.split_last() {
            walk(before);
        }
        let programs = programs.to_vec();
        std::panic::catch_unwind(move || walk(&programs)).is_err()
    }

    #[test]
    fn walks_outside_of_the_diagram() {
        // the valid neighbours first, so that the rejections below are about one step
        assert!(!rejected(&[
            UNROLLED_BASE,
            UNROLLED_RECURSION,
            BRIDGE,
            UNIFIED_RECURSION
        ]));
        assert!(!rejected(&[
            BRIDGE,
            UNIFIED_RECURSION,
            FIRST_COMPRESSION,
            COMPRESSION
        ]));

        // going back to unrolled proofs after the bridge, with and without unrolled layers
        assert!(rejected(&[UNROLLED_BASE, BRIDGE, UNROLLED_RECURSION]));
        assert!(rejected(&[BRIDGE, UNROLLED_BASE]));
        // a proof with delegation after compression started
        assert!(rejected(&[
            BRIDGE,
            UNIFIED_RECURSION,
            FIRST_COMPRESSION,
            UNIFIED_RECURSION
        ]));
        // compression straight from the base, from unrolled layers, from the bridge
        assert!(rejected(&[FIRST_COMPRESSION]));
        assert!(rejected(&[UNROLLED_BASE, FIRST_COMPRESSION]));
        assert!(rejected(&[BRIDGE, FIRST_COMPRESSION]));
        // the final step without a compression proof before it, and after two of them
        assert!(rejected(&[BRIDGE, UNIFIED_RECURSION, FINAL_COMPRESSION]));
        assert!(rejected(&[
            BRIDGE,
            UNIFIED_RECURSION,
            FIRST_COMPRESSION,
            FINAL_COMPRESSION
        ]));
        assert!(rejected(&[
            BRIDGE,
            UNIFIED_RECURSION,
            FIRST_COMPRESSION,
            COMPRESSION,
            COMPRESSION,
            FINAL_COMPRESSION
        ]));
        // three compression proofs, and anything after the final step
        assert!(rejected(&[
            BRIDGE,
            UNIFIED_RECURSION,
            FIRST_COMPRESSION,
            COMPRESSION,
            COMPRESSION,
            COMPRESSION
        ]));
        for program in [
            COMPRESSION,
            FINAL_COMPRESSION,
            UNIFIED_RECURSION,
            UNROLLED_BASE,
        ] {
            let mut programs = diagram_chain(1, 1, true);
            programs.push(program);
            assert!(rejected(&programs));
        }
    }

    #[test]
    fn a_program_at_the_position_of_another() {
        // the pair rule puts the first proof of a kind at the lower position, so a repeat
        // of a different program at the upper one fails the equality of end parameters
        let mut chain = walk(&[BRIDGE, UNIFIED_RECURSION]);
        let different = end_params(UNIFIED_RECURSION + 1000);
        let result = std::panic::catch_unwind(move || {
            chain.advance(VerifiedProof::UnifiedWithDelegation, &different)
        });
        assert!(result.is_err());
    }

    #[test]
    fn try_advance_reports_and_keeps_the_chain() {
        let try_last = |programs: &[u32], last: u32| {
            let mut chain = walk(programs);
            let before = chain;
            let result = chain.try_advance(proof_kind(last), &end_params(last));
            if result.is_err() {
                assert_eq!(chain, before);
            }
            result
        };
        use ChainAdvanceError::*;

        assert_eq!(try_last(&[BRIDGE], UNROLLED_BASE), Err(GoingBack));
        assert_eq!(
            try_last(&diagram_chain(0, 1, false)[..3], UNIFIED_RECURSION),
            Err(GoingBack)
        );
        assert_eq!(
            try_last(&diagram_chain(1, 1, true), COMPRESSION),
            Err(GoingBack)
        );
        assert_eq!(try_last(&[BRIDGE], FIRST_COMPRESSION), Err(SkippedPosition));
        assert_eq!(
            try_last(&diagram_chain(0, 1, false)[..3], FINAL_COMPRESSION),
            Err(SkippedPosition)
        );
        assert_eq!(
            try_last(&diagram_chain(0, 1, false), COMPRESSION),
            Err(TooManyProofs)
        );
        assert_eq!(
            try_last(&diagram_chain(0, 1, false), FINAL_COMPRESSION),
            Err(TooManyProofs)
        );
        assert_eq!(
            try_last(&diagram_chain(0, 1, true), FINAL_COMPRESSION),
            Err(TooManyProofs)
        );
        // another program where the unified recursion one is recorded
        let mut chain = walk(&[BRIDGE, UNIFIED_RECURSION]);
        let before = chain;
        assert_eq!(
            chain.try_advance(VerifiedProof::UnifiedWithDelegation, &end_params(1000)),
            Err(DifferentProgram)
        );
        assert_eq!(chain, before);
        assert_eq!(
            try_last(&[BRIDGE, UNIFIED_RECURSION], UNIFIED_RECURSION),
            Ok(())
        );

        let mut no_base = Chain::begin(&[0u32; 8]);
        assert_eq!(
            no_base.try_advance(VerifiedProof::Unrolled, &end_params(UNROLLED_BASE)),
            Err(NoBaseProgram)
        );
    }

    #[test]
    fn single_proof_positions_have_one_record() {
        // the same kind again goes to the upper position of the pair, and the final step has
        // no upper position
        let mut programs = diagram_chain(1, 1, true);
        programs.push(FINAL_COMPRESSION);
        assert!(rejected(&programs));

        let chain = walk(&diagram_chain(2, 3, true));
        let (_, state) = chain.record();
        assert_eq!(state[COUNTER_UNROLLED_RECURSION], 1);
        assert_eq!(state[COUNTER_UNIFIED_RECURSION], 3);
        assert_eq!(state[COUNTER_COMPRESSION], 1);
    }

    fn parse_is_rejected(chain: &Chain, state: [u32; RECURSION_CHAIN_REGISTER_WORDS]) -> bool {
        let preimage = chain.preimage_for_verifier().to_vec();
        std::panic::catch_unwind(move || {
            let mut source = Words(preimage.into_iter());
            Chain::from_non_determinism_source_and_register_state(&mut source, &state)
        })
        .is_err()
    }

    #[test]
    fn register_states_that_no_chain_has() {
        let chain = walk(&diagram_chain(2, 2, false));
        let (_, state) = chain.record();
        assert!(!parse_is_rejected(&chain, state));

        // not a set of milestones
        let mut bad = state;
        bad[REGISTER_WORD_MILESTONES] = MILESTONE_FIRST_COMPRESSION;
        assert!(parse_is_rejected(&chain, bad));
        // a milestone less than the preimage has records for
        let mut bad = state;
        bad[REGISTER_WORD_MILESTONES] = ChainMilestones::UnrolledThenUnified.to_register_value();
        assert!(parse_is_rejected(&chain, bad));
        // a record without its counter
        let mut bad = state;
        bad[COUNTER_UNROLLED_RECURSION] = 0;
        assert!(parse_is_rejected(&chain, bad));
        // compression without a proof of the unified recursion program
        let mut bad = state;
        bad[COUNTER_UNIFIED_RECURSION] = 0;
        assert!(parse_is_rejected(&chain, bad));
        // more compression proofs than a chain has
        let mut bad = state;
        bad[COUNTER_COMPRESSION] = MAX_COMPRESSION_PROOFS + 1;
        assert!(parse_is_rejected(&chain, bad));
        // the final step after two compression proofs
        let mut bad = state;
        bad[REGISTER_WORD_MILESTONES] =
            ChainMilestones::UnrolledThenFinalCompression.to_register_value();
        assert!(parse_is_rejected(&chain, bad));

        // a record without its milestone: only the check of empty positions sees it
        let chain = walk(&[BRIDGE]);
        let (_, mut bad) = chain.record();
        assert!(!parse_is_rejected(&chain, bad));
        bad[REGISTER_WORD_MILESTONES] = ChainMilestones::Base.to_register_value();
        assert!(parse_is_rejected(&chain, bad));

        // unrolled recursion proofs in a chain without unrolled layers
        let chain = walk(&diagram_chain(0, 1, false));
        let (_, mut bad) = chain.record();
        bad[COUNTER_UNROLLED_RECURSION] = 1;
        assert!(parse_is_rejected(&chain, bad));
    }
}

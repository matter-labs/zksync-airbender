//! Exact registry of full-statement verifier guests under
//! `tools/gkr_verifier/full_statement_verifiers/`.
//!
//! With the `embedded_fsv` feature every registered ELF is also compiled into the binary
//! ([`FsvDescriptor::embedded_elf`]), so a binary needs no checkout at run time.

use crate::prover::common_constants::{RomGeometry, L1_WRAP_ROM, REGULAR_ROM};
use crate::prover::definitions::USE_REDUCED_BLAKE2_ROUNDS;

pub use crate::prover::definitions::{BlakeMode, SecurityLevel, SoundnessMode};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FsvProgram {
    UnrolledBaseLayer,
    UnrolledRecursionLayer,
    UnifiedRecursionLayer,
}

impl FsvProgram {
    #[must_use]
    pub const fn reduced_rounds(self) -> bool {
        USE_REDUCED_BLAKE2_ROUNDS
    }
}

/// The statement a guest verifies within its layer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FsvProfile {
    /// The recursion pipeline's statement.
    Standard,
    /// Unified recursion verifying the merged-mode compression schedule.
    Compression,
    /// The mode's last compression statement linked for the wrap ROM.
    L1Wrap,
}

impl FsvProfile {
    #[must_use]
    pub const fn rom(self) -> RomGeometry {
        match self {
            Self::L1Wrap => L1_WRAP_ROM,
            Self::Standard | Self::Compression => REGULAR_ROM,
        }
    }
}

/// How a guest ends its execution. The statement it verifies is the same for both.
#[derive(
    Clone, Copy, PartialEq, Eq, Hash, Debug, Default, serde::Serialize, serde::Deserialize,
)]
pub enum FsvExit {
    /// `riscv_common::exit_execution_recursion_extended`.
    #[default]
    Plain,
    /// `riscv_common::exit_execution_recursion_zk_extended`: the zero-knowledge masking sequence
    /// (`riscv_common::zk_masking`) runs after(!) the final registers are set (as it touches RAM). Never an
    /// [`FsvProfile::L1Wrap`] guest.
    ZkMasking,
}

impl FsvExit {
    #[must_use]
    pub const fn is_plain(&self) -> bool {
        matches!(self, Self::Plain)
    }
}

/// Exact identity of a full-statement verifier guest.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FsvDescriptor {
    pub soundness_mode: SoundnessMode,
    pub program: FsvProgram,
    pub profile: FsvProfile,
    pub blake: BlakeMode,
    pub exit: FsvExit,
}

impl FsvDescriptor {
    /// A standard-profile descriptor of a guest with the plain exit.
    #[must_use]
    pub const fn new(soundness_mode: SoundnessMode, program: FsvProgram, blake: BlakeMode) -> Self {
        Self {
            soundness_mode,
            program,
            profile: FsvProfile::Standard,
            blake,
            exit: FsvExit::Plain,
        }
    }

    /// The compression guest of a profile, with the plain exit.
    #[must_use]
    pub const fn compression(soundness_mode: SoundnessMode, profile: FsvProfile) -> Self {
        Self {
            soundness_mode,
            program: FsvProgram::UnifiedRecursionLayer,
            profile,
            blake: BlakeMode::BlakeSpecialOpcodes,
            exit: FsvExit::Plain,
        }
    }

    /// Whether a guest is built for this descriptor, that is whether [`FSV_REGISTRY`] has it.
    #[must_use]
    pub fn is_built(&self) -> bool {
        FSV_REGISTRY.iter().any(|entry| entry.descriptor == *self)
    }

    /// Path relative to the FSV root. Panics if this descriptor has no built guest.
    #[must_use]
    pub fn relative_path(&self) -> &'static str {
        FSV_REGISTRY[self.registry_index()].relative_path
    }

    /// The ELF compiled into this binary: `Some` exactly when built with the `embedded_fsv`
    /// feature. Panics if this descriptor has no built guest.
    #[cfg(feature = "embedded_fsv")]
    #[must_use]
    pub fn embedded_elf(&self) -> Option<&'static [u8]> {
        Some(EMBEDDED_FSV[self.registry_index()])
    }

    /// The ELF compiled into this binary: `Some` exactly when built with the `embedded_fsv`
    /// feature.
    #[cfg(not(feature = "embedded_fsv"))]
    #[must_use]
    pub fn embedded_elf(&self) -> Option<&'static [u8]> {
        None
    }

    fn registry_index(&self) -> usize {
        FSV_REGISTRY
            .iter()
            .position(|entry| entry.descriptor == *self)
            .unwrap_or_else(|| panic!("no full-statement verifier is built for {self:?}"))
    }
}

/// A built guest: its descriptor and its path relative to the FSV root.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FsvRegistryEntry {
    pub descriptor: FsvDescriptor,
    pub relative_path: &'static str,
}

const fn entry(
    soundness_mode: SoundnessMode,
    program: FsvProgram,
    profile: FsvProfile,
    blake: BlakeMode,
    exit: FsvExit,
    relative_path: &'static str,
) -> FsvRegistryEntry {
    FsvRegistryEntry {
        descriptor: FsvDescriptor {
            soundness_mode,
            program,
            profile,
            blake,
            exit,
        },
        relative_path,
    }
}

/// Declares [`FSV_REGISTRY`] and, with `embedded_fsv`, the ELF of each entry, so every
/// registered guest is embedded.
macro_rules! fsv_registry {
    ($(entry($mode:expr, $program:expr, $profile:expr, $blake:expr, $exit:expr, $path:literal $(,)?)),* $(,)?) => {
        /// Every built guest, grouped by soundness mode.
        pub const FSV_REGISTRY: &[FsvRegistryEntry] = {
            use BlakeMode::{BlakeSpecialOpcodes, Compression};
            use FsvExit::{Plain, ZkMasking};
            use FsvProfile::{L1Wrap, Standard};
            use FsvProgram::*;
            use SoundnessMode::{EthproofsSoundnessCalc, PessimisticConjecture};
            &[$(entry($mode, $program, $profile, $blake, $exit, $path)),*]
        };

        /// The ELF of each [`FSV_REGISTRY`] entry, index for index.
        #[cfg(feature = "embedded_fsv")]
        static EMBEDDED_FSV: [&[u8]; FSV_REGISTRY.len()] = [$(include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tools/gkr_verifier/full_statement_verifiers/",
            $path
        ))),*];
    };
}

fsv_registry! {
    entry(
        PessimisticConjecture,
        UnrolledBaseLayer,
        Standard,
        Compression,
        Plain,
        "pessimistic_conjecture/fsv_unrolled_base_layer_sec_100_blake2_with_compression.elf",
    ),
    entry(
        PessimisticConjecture,
        UnrolledRecursionLayer,
        Standard,
        Compression,
        Plain,
        "pessimistic_conjecture/fsv_unrolled_recursion_layer_sec_100_blake2_with_compression.elf",
    ),
    entry(
        PessimisticConjecture,
        UnifiedRecursionLayer,
        Standard,
        Compression,
        Plain,
        "pessimistic_conjecture/fsv_unified_recursion_layer_sec_100_blake2_with_compression.elf",
    ),
    entry(
        PessimisticConjecture,
        UnifiedRecursionLayer,
        Standard,
        BlakeSpecialOpcodes,
        Plain,
        "pessimistic_conjecture/fsv_unified_recursion_layer_sec_100_special_opcodes_extension.elf",
    ),
    entry(
        PessimisticConjecture,
        UnifiedRecursionLayer,
        FsvProfile::Compression,
        BlakeSpecialOpcodes,
        Plain,
        "pessimistic_conjecture/fsv_unified_recursion_layer_sec_100_compression_special_opcodes_extension.elf",
    ),
    entry(
        PessimisticConjecture,
        UnifiedRecursionLayer,
        L1Wrap,
        BlakeSpecialOpcodes,
        Plain,
        "pessimistic_conjecture/fsv_unified_recursion_layer_sec_100_compression_final_wrap_special_opcodes_extension.elf",
    ),
    entry(
        EthproofsSoundnessCalc,
        UnrolledBaseLayer,
        Standard,
        Compression,
        Plain,
        "ethproofs_soundcalc/fsv_unrolled_base_layer_sec_100_blake2_with_compression.elf",
    ),
    entry(
        EthproofsSoundnessCalc,
        UnrolledRecursionLayer,
        Standard,
        Compression,
        Plain,
        "ethproofs_soundcalc/fsv_unrolled_recursion_layer_sec_100_blake2_with_compression.elf",
    ),
    entry(
        EthproofsSoundnessCalc,
        UnifiedRecursionLayer,
        Standard,
        Compression,
        Plain,
        "ethproofs_soundcalc/fsv_unified_recursion_layer_sec_100_blake2_with_compression.elf",
    ),
    entry(
        EthproofsSoundnessCalc,
        UnifiedRecursionLayer,
        Standard,
        BlakeSpecialOpcodes,
        Plain,
        "ethproofs_soundcalc/fsv_unified_recursion_layer_sec_100_special_opcodes_extension.elf",
    ),
    entry(
        EthproofsSoundnessCalc,
        UnifiedRecursionLayer,
        FsvProfile::Compression,
        BlakeSpecialOpcodes,
        Plain,
        "ethproofs_soundcalc/fsv_unified_recursion_layer_sec_100_compression_special_opcodes_extension.elf",
    ),
    entry(
        EthproofsSoundnessCalc,
        UnifiedRecursionLayer,
        FsvProfile::Compression,
        BlakeSpecialOpcodes,
        ZkMasking,
        "ethproofs_soundcalc/fsv_unified_recursion_layer_sec_100_compression_zk_exit_special_opcodes_extension.elf",
    ),
    entry(
        EthproofsSoundnessCalc,
        UnifiedRecursionLayer,
        L1Wrap,
        BlakeSpecialOpcodes,
        Plain,
        "ethproofs_soundcalc/fsv_unified_recursion_layer_sec_100_compression_wrap_special_opcodes_extension.elf",
    ),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tags_roundtrip_through_parse() {
        for mode in BlakeMode::ALL {
            assert_eq!(BlakeMode::parse(mode.tag()), Some(*mode));
        }
        assert_eq!(BlakeMode::parse("nonsense"), None);
    }

    #[test]
    fn descriptors_are_unique_and_no_wrap_guest_has_the_zk_exit() {
        for (index, entry) in FSV_REGISTRY.iter().enumerate() {
            assert_eq!(entry.descriptor.registry_index(), index, "{entry:?}");
            assert!(
                entry.descriptor.profile != FsvProfile::L1Wrap
                    || entry.descriptor.exit == FsvExit::Plain,
                "{entry:?}"
            );
            assert_eq!(
                entry.relative_path.contains("_zk_exit_"),
                entry.descriptor.exit == FsvExit::ZkMasking,
                "{entry:?}"
            );
        }
    }

    #[test]
    fn embedded_elves_match_the_checkout() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../tools/gkr_verifier/full_statement_verifiers");
        for entry in FSV_REGISTRY {
            let embedded = entry.descriptor.embedded_elf();
            if cfg!(feature = "embedded_fsv") {
                let on_disk = std::fs::read(root.join(entry.relative_path)).unwrap();
                assert!(
                    embedded == Some(on_disk.as_slice()),
                    "{:?}: the embedded ELF differs from {}",
                    entry.descriptor,
                    entry.relative_path
                );
            } else {
                assert!(embedded.is_none());
            }
        }
    }
}

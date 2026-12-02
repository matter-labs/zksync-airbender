module
public import Proven.Blake2Round.Construction.Clocks
public import Proven.Compiler.WorkerWitnesses.Common
public import Proven.Compiler.WorkerSourceCompleteness.BlakeRound

@[expose] public section
namespace Airbender.Blake2Round.Construction
open Trace.Construction Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- All actual source equations and queries hold at arbitrary admissible two-limb clocks. -/
theorem holds (x : RowInput) (valid : Valid x) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment x))
      (Blake2Round.clockConstraints Blake2Round.setupTable) := by
  apply Verification.holds_append
  · exact FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr ⟨equations_hold x valid,core_lookups_hold x valid⟩
  · apply NonVacuous.holds_of_get
    · intro i impossible
      cases impossible
    · exact timestamps x valid

/-- Every physical scalar gate and every exact native lookup is constructed from
    the operands and their actual clocks, without a native-acceptance premise. -/
noncomputable def native (x : RowInput) (valid : Valid x) : WorkerCertificate :=
  WorkerWitnesses.ofExtension .blakeRound (assignment x)
    (NativeExtension.BlakeRound.native_of_equations _
      (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp (holds x valid)).1)
    (fun physical placement => WorkerConstraints.BlakeRound.arguments_of_description physical _ placement (holds x valid))
    (by rfl)

theorem native_family (x : RowInput) (valid : Valid x) : (native x valid).family = .blakeRound := rfl

end Airbender.Blake2Round.Construction

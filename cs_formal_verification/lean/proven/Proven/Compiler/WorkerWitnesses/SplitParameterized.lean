module
public import Proven.Compiler.WorkerWitnesses.Split

@[expose] public section
namespace Airbender.Compiler.WorkerWitnesses.SplitParameterized
open Arithmetic NonVacuous.KeccakSplitSpan
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem parity_equations (x : RowInput)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment (Parity.assignment (p := babyBearModulus) x))
      (Keccak.Split.ColumnParity.clockConstraints Keccak.Split.ColumnParity.setup)) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (Parity.assignment (p := babyBearModulus) x))
      (Circuit.equations Captures.KeccakColumnParity.imported.circuit) := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have same : FlatOperation.constraints (Keccak.Split.ColumnParity.clockConstraints
        (Keccak.Split.ColumnParity.setup (p := babyBearModulus))) =
        FlatOperation.constraints (Circuit.equations Captures.KeccakColumnParity.imported.circuit) := by kernel_rfl
    rw [←same]
    exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).1
  · have empty : FlatOperation.lookups (Circuit.equations (p := babyBearModulus) Captures.KeccakColumnParity.imported.circuit) = [] := by kernel_rfl
    intro query member
    rw [empty] at member
    cases member

theorem theta_equations (x : RowInput)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment (ThetaRho.assignment (p := babyBearModulus) x))
      (Keccak.Split.ThetaRho.clockConstraints Keccak.Split.ThetaRho.setup)) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (ThetaRho.assignment (p := babyBearModulus) x))
      (Circuit.equations Captures.KeccakThetaRho.imported.circuit) := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have same : FlatOperation.constraints (Keccak.Split.ThetaRho.clockConstraints
        (Keccak.Split.ThetaRho.setup (p := babyBearModulus))) =
        FlatOperation.constraints (Circuit.equations Captures.KeccakThetaRho.imported.circuit) := by kernel_rfl
    rw [←same]
    exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).1
  · have empty : FlatOperation.lookups (Circuit.equations (p := babyBearModulus) Captures.KeccakThetaRho.imported.circuit) = [] := by kernel_rfl
    intro query member
    rw [empty] at member
    cases member

theorem chi_equations (x : RowInput)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment (Chi.assignment (p := babyBearModulus) x))
      (Keccak.Split.Chi5.clockConstraints Keccak.Split.Chi5.setup)) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (Chi.assignment (p := babyBearModulus) x))
      (Circuit.equations Captures.KeccakChi5.imported.circuit) := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have same : FlatOperation.constraints (Keccak.Split.Chi5.clockConstraints
        (Keccak.Split.Chi5.setup (p := babyBearModulus))) =
        FlatOperation.constraints (Circuit.equations Captures.KeccakChi5.imported.circuit) := by kernel_rfl
    rw [←same]
    exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).1
  · have empty : FlatOperation.lookups (Circuit.equations (p := babyBearModulus) Captures.KeccakChi5.imported.circuit) = [] := by kernel_rfl
    intro query member
    rw [empty] at member
    cases member

/-- Arbitrary valid parity operands construct all native gates and lookups. -/
noncomputable def columnParity (x : RowInput) (valid : x.Valid) (kind : Keccak.Split.kindAt x.call = .columnParity)
    (previous : ∀ j < 14, x.previous j < x.invocation+2) : WorkerCertificate := by
  have holds := Parity.holds (p := babyBearModulus) x valid kind previous rfl
  exact ofExtension .columnParity (Parity.assignment x)
    (WorkerExtension.KeccakColumnParity.extension _ (parity_equations x holds))
    (fun physical placement => WorkerConstraints.KeccakColumnParity.arguments_of_description physical _ placement holds)
    (by rfl)

/-- Arbitrary valid theta/rho operands and schedule clocks construct a native row. -/
noncomputable def thetaRho (x : RowInput) (valid : x.Valid) (kind : Keccak.Split.kindAt x.call = .thetaRho)
    (clocks : ThetaRho.Clocks x) : WorkerCertificate := by
  have holds := ThetaRho.holds (p := babyBearModulus) x valid kind clocks rfl
  exact ofExtension .thetaRho (ThetaRho.assignment x)
    (WorkerExtension.KeccakThetaRho.extension _ (theta_equations x holds))
    (fun physical placement => WorkerConstraints.KeccakThetaRho.arguments_of_description physical _ placement holds)
    (by rfl)

/-- Arbitrary valid chi operands and schedule clocks construct a native row. -/
noncomputable def chi5 (x : RowInput) (valid : x.Valid) (kind : Keccak.Split.kindAt x.call = .chi5)
    (clocks : Chi.Clocks x) : WorkerCertificate := by
  have holds := Chi.holds (p := babyBearModulus) x valid kind clocks rfl
  exact ofExtension .chi5 (Chi.assignment x)
    (WorkerExtension.KeccakChi5.extension _ (chi_equations x holds))
    (fun physical placement => WorkerConstraints.KeccakChi5.arguments_of_description physical _ placement holds)
    (by rfl)

end Airbender.Compiler.WorkerWitnesses.SplitParameterized

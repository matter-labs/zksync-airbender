module
public import Proven.Compiler.WorkerWitnesses.Common
public import Proven.Compiler.WorkerSourceCompleteness.BlakeG
public import Proven.Compiler.WorkerSourceCompleteness.BlakeRound
public import Proven.NonVacuous.Blake2GSpan.Row
public import Proven.NonVacuous.Blake2RoundSpan.Row

@[expose] public section
namespace Airbender.Compiler.WorkerWitnesses.Parameterized
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Arbitrary valid G-row operands, pointers and predecessor clocks construct
    every cached scalar gate and every actual native worker lookup. -/
noncomputable def blakeG (x : NonVacuous.Blake2GSpan.RowInput) (valid : x.Valid) : WorkerCertificate :=
  ofExtension .blakeG x.assignment
    (NativeExtension.BlakeG.native_of_equations _
      (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp (NonVacuous.Blake2GSpan.holds (p := babyBearModulus) x valid rfl)).1)
    (fun physical placement => WorkerConstraints.BlakeG.arguments_of_description physical _ placement
      (NonVacuous.Blake2GSpan.holds (p := babyBearModulus) x valid rfl))
    (by rfl)

theorem blakeG_family (x : NonVacuous.Blake2GSpan.RowInput) (valid : x.Valid) :
    (blakeG x valid).family = .blakeG := rfl

/-- Valid round-row operands and clocks construct a complete native worker
    certificate for every reduced/right/compression flag combination. -/
noncomputable def blakeRound (x : NonVacuous.Blake2RoundSpan.RowInput) (valid : x.Valid) : WorkerCertificate :=
  ofExtension .blakeRound x.assignment
    (NativeExtension.BlakeRound.native_of_equations _
      (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp (NonVacuous.Blake2RoundSpan.holds (p := babyBearModulus) rfl valid)).1)
    (fun physical placement => WorkerConstraints.BlakeRound.arguments_of_description physical _ placement
      (NonVacuous.Blake2RoundSpan.holds (p := babyBearModulus) rfl valid))
    (by rfl)

theorem blakeRound_family (x : NonVacuous.Blake2RoundSpan.RowInput) (valid : x.Valid) :
    (blakeRound x valid).family = .blakeRound := rfl

end Airbender.Compiler.WorkerWitnesses.Parameterized

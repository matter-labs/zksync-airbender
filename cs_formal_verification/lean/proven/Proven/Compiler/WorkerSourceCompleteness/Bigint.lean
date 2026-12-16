module
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part000
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part001
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part002
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part003
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part004
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part005
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part006
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part007
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part008

@[expose] public section
namespace Airbender.Compiler.NativeExtension.Bigint
open NativeArithmetic SourceCompleteness
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

private theorem source_checked :
    SourceCorrespondence.sourceChecks sourceSlot
      (FlatOperation.constraints (WorkerConstraints.constraints .bigint))
      FullArithmeticNative.BigintCached.native.artifact.source (List.range 135) = true := by
  exact SourceCorrespondence.sourceChecks_append part000 (SourceCorrespondence.sourceChecks_append part001 (SourceCorrespondence.sourceChecks_append part002 (SourceCorrespondence.sourceChecks_append part003 (SourceCorrespondence.sourceChecks_append part004 (SourceCorrespondence.sourceChecks_append part005 (SourceCorrespondence.sourceChecks_append part006 (SourceCorrespondence.sourceChecks_append part007 (part008))))))))

/-- Every imported worker equation supplies the exact source polynomial of the
    captured cached compiler, with its actual native input permutation. -/
theorem source_of_equations (logical : Nat → F)
    (holds : ∀ e ∈ FlatOperation.constraints (WorkerConstraints.constraints .bigint),
      e.eval (Verification.environment logical) = 0) :
    Satisfies FullArithmeticNative.BigintCached.native.artifact.source (inputValues logical) :=
  SourceCorrespondence.checked_source source_checked logical (inputValues logical)
    (fun e he i hi => input_agrees logical i (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp scope_checked e he) i hi))) holds

/-- The constructed logical worker assignment extends to every cached native
    scalar gate while retaining every logical placement. -/
theorem native_of_equations (logical : Nat → F)
    (holds : ∀ e ∈ FlatOperation.constraints (WorkerConstraints.constraints .bigint),
      e.eval (Verification.environment logical) = 0) :
    ∃ physical, Holds Captures.Bigint.imported.circuit physical ∧
      PlacementAgreement Captures.Bigint.imported.circuit physical logical :=
  extension_preserves logical (source_of_equations logical holds)

end Airbender.Compiler.NativeExtension.Bigint

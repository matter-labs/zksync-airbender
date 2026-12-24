module
public import Proven.Compiler.SourceCorrespondence
public import Proven.Compiler.NativeExtension.BlakeG
public import Proven.Compiler.WorkerConstraints.BlakeG
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Compiler.NativeExtension.BlakeG
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

private def inverse : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 94, 95, 83, 96, 97, 84, 98, 99, 85, 100, 101, 86, 102, 103, 87, 104, 105, 88, 106, 107, 89, 108, 109, 90, 110, 111, 91, 92, 93]
private def sourceSlot (i : Nat) : Fin 112 := Fin.ofNat 112 ((inverse[i]?).getD 0)

private theorem slot_checked :
    (List.range 112).all (fun i => decide ((inputLogicalIndices[(sourceSlot i).val]?).getD 0 = i)) = true := by
  kernel_rfl

private theorem input_agrees (logical : Nat → F) (i : Nat) (bound : i < 112) :
    inputValues logical (sourceSlot i) = logical i := by
  have checked := of_decide_eq_true (List.all_eq_true.mp slot_checked i (List.mem_range.mpr bound))
  exact congrArg logical checked

private theorem source_checked :
    SourceCorrespondence.sourceChecks sourceSlot
      (FlatOperation.constraints (WorkerConstraints.constraints .blakeG))
      FullArithmeticNative.BlakeGCached.native.artifact.source (List.range 32) = true := by kernel_rfl

private theorem scope_checked :
    (FlatOperation.constraints (WorkerConstraints.constraints .blakeG)).all (fun e =>
      (CleanExpression.inputs e).all (fun i => decide (i < 112))) = true := by kernel_rfl

/-- Every imported worker equation supplies the exact source polynomial of the
    captured cached compiler, with its actual native input permutation. -/
theorem source_of_equations (logical : Nat → F)
    (holds : ∀ e ∈ FlatOperation.constraints (WorkerConstraints.constraints .blakeG),
      e.eval (Verification.environment logical) = 0) :
    Satisfies FullArithmeticNative.BlakeGCached.native.artifact.source (inputValues logical) :=
  SourceCorrespondence.checked_source source_checked logical (inputValues logical)
    (fun e he i hi => input_agrees logical i (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp scope_checked e he) i hi))) holds

/-- The constructed logical worker assignment extends to every cached native
    scalar gate while retaining every logical placement. -/
theorem native_of_equations (logical : Nat → F)
    (holds : ∀ e ∈ FlatOperation.constraints (WorkerConstraints.constraints .blakeG),
      e.eval (Verification.environment logical) = 0) :
    ∃ physical, Holds Captures.BlakeG.imported.circuit physical ∧
      PlacementAgreement Captures.BlakeG.imported.circuit physical logical :=
  extension_preserves logical (source_of_equations logical holds)

end Airbender.Compiler.NativeExtension.BlakeG

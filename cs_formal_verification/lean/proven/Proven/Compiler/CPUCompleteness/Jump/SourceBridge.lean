module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.NativeExtension.JumpBranch
public import Proven.Compiler.CPUCompleteness.Jump.Soundness
public import Proven.GKRProtocol.CleanArithmetic

@[expose] public section
namespace Airbender.Compiler.NativeExtension.JumpBranch
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Inverse of the captured native input-bank permutation. -/
private def sourceSlot (i : Nat) : Fin 55 := Fin.ofNat 55 i

private theorem slot_checked :
    (List.range 55).all (fun i => decide ((inputLogicalIndices[(sourceSlot i).val]?).getD 0 = i)) = true := by
  kernel_rfl

private theorem input_agrees (logical : Nat → F) (i : Nat) (bound : i < 55) :
    inputValues logical (sourceSlot i) = logical i := by
  have h := of_decide_eq_true (List.all_eq_true.mp slot_checked i (List.mem_range.mpr bound))
  exact congrArg logical h

/-- Every source row is paired with a checked structured equation. Both lengths are checked. -/
private def sourceChecks (rows : List (Airbender.Expression F)) :
    List (Polynomial 55 F) → List Nat → Bool
  | [], [] => true
  | q :: qs, i :: indices =>
      (rows[i]?.any fun e => equal q (CleanExpression.polynomial sourceSlot e)) && sourceChecks rows qs indices
  | _, _ => false

private theorem checked_source {rows : List (Airbender.Expression F)}
    {polynomials : List (Polynomial 55 F)} {indices : List Nat}
    (checked : sourceChecks rows polynomials indices = true)
    (logical : Nat → F)
    (scope : ∀ e ∈ rows, ∀ i ∈ CleanExpression.inputs e, i < 55)
    (holds : ∀ e ∈ rows, e.eval (Verification.environment logical) = 0) :
    Satisfies polynomials (inputValues logical) := by
  induction polynomials generalizing indices with
  | nil => intro q member; cases member
  | cons q qs ih =>
    cases indices with
    | nil => cases checked
    | cons i indices =>
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp checked
      intro polynomial member
      rcases List.mem_cons.mp member with rfl | member
      · cases found : rows[i]? with
        | none => simp [found] at first
        | some e =>
          have identity : equal polynomial (CleanExpression.polynomial sourceSlot e) = true := by simpa [found] using first
          have present := List.mem_of_getElem? found
          exact (equal_sound identity (inputValues logical)).trans
            ((CleanExpression.polynomial_value e sourceSlot (inputValues logical)
              (Verification.environment logical) (fun j hj => input_agrees logical j (scope e present j hj))).trans
              (holds e present))
      · exact ih rest polynomial member

private def cleanOrder : List Nat := List.range 12 ++ List.range' 14 9 ++ [12,13] ++ List.range' 23 3

private theorem source_checked :
    sourceChecks (FlatOperation.constraints (Airbender.JumpBranchSlt.importedConstraints (p := babyBearModulus)))
      FullArithmeticNative.JumpBranchCached.native.artifact.source cleanOrder = true := by kernel_rfl

private theorem scope_checked :
    (FlatOperation.constraints (Airbender.JumpBranchSlt.importedConstraints (p := babyBearModulus))).all (fun e =>
      (CleanExpression.inputs e).all (fun i => decide (i < 55))) = true := by kernel_rfl

/-- The complete imported BabyBear equations imply the exact source polynomial premise
    of the cached native compiler, with its actual input-bank order. -/
theorem source_of_equations (logical : Nat → F)
    (holds : ∀ e ∈ FlatOperation.constraints (Airbender.JumpBranchSlt.importedConstraints (p := babyBearModulus)),
      e.eval (Verification.environment logical) = 0) :
    Satisfies FullArithmeticNative.JumpBranchCached.native.artifact.source (inputValues logical) :=
  checked_source source_checked logical
    (fun e he i hi => of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp scope_checked e he) i hi)) holds

/-- Construct actual cached BabyBear gates and preserve every logical source placement. -/
theorem native_of_equations (logical : Nat → F)
    (holds : ∀ e ∈ FlatOperation.constraints (Airbender.JumpBranchSlt.importedConstraints (p := babyBearModulus)),
      e.eval (Verification.environment logical) = 0) :
    ∃ physical, Holds Captures.JumpBranch.imported.circuit physical ∧
      PlacementAgreement Captures.JumpBranch.imported.circuit physical logical :=
  extension_preserves logical (source_of_equations logical holds)

end Airbender.Compiler.NativeExtension.JumpBranch

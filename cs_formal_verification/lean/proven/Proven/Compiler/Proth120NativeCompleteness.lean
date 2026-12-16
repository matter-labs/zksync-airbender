module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.Proth120NativeCompletenessCore
public import Human.Helpers.Completeness

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.Completeness
open Compiler.Proth120Native
set_option warningAsError true
set_option maxRecDepth 32768

noncomputable def logicalIndex (address : GKRAddress) : Nat :=
  ((placements.find? (fun entry => entry.2 == address)).map Prod.fst).getD 0

/-- Materialize the physical wires from their unique captured logical placements. -/
noncomputable def physical (logical : Nat → F) (address : GKRAddress) : F := logical (logicalIndex address)

private theorem placement_checked :
    placements.all (fun entry => decide (logicalIndex entry.2 = entry.1)) = true := by kernel_rfl

theorem physical_agrees (logical : Nat → F) :
    ∀ entry ∈ placements, logical entry.1 = physical logical entry.2 := by
  intro entry member
  exact congrArg logical (of_decide_eq_true (List.all_eq_true.mp placement_checked entry member)).symm

private def sourceOrder : List Nat :=
  List.range' 41 36 ++ [0] ++ List.range' 77 8 ++ List.range' 1 40 ++ List.range' 85 35

private theorem source_checked (setup : Table F (fields 10)) :
    checkRows nativeCoordinates nativeScalar placements gates
      (FlatOperation.constraints (importedConstraints setup)) sourceOrder = true := by kernel_rfl

private theorem order_checked :
    (List.range gates.length).all (fun i => decide (i ∈ sourceOrder)) = true := by kernel_rfl

/-- Every structured arithmetic assignment extends to every native sparse gate, with
    all logical placements preserved. The reverse certificate covers all 120 gates. -/
theorem arithmetic (setup : Table F (fields 10)) (logical : Nat → F)
    (holds : ∀ e ∈ FlatOperation.constraints (importedConstraints setup),
      e.eval (Verification.environment logical) = 0) : NativeArithmetic (physical logical) logical :=
  ⟨native_rows_complete (source_checked setup)
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp order_checked i hi))
    (physical_agrees logical) holds,
    physical_agrees logical⟩

private theorem assertion_member {e : Expression F} {ops : List (FlatOperation F)}
    (member : e ∈ FlatOperation.constraints ops) : FlatOperation.assert e ∈ ops := by
  induction ops using FlatOperation.induct with
  | empty => cases member
  | assert head rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih member)
  | lookup head rest ih => exact List.mem_cons_of_mem _ (ih member)

/-- Arithmetic assertions do not depend on a lookup table's interpretation. -/
private def arithmeticSetup : Table F (fields 10) where
  name := "arithmetic-only"
  Contains _ _ := False

theorem equations_realized {logical : Nat → F} (equations : EquationsHold logical) :
    ∃ physical, NativeArithmetic physical logical :=
  ⟨physical logical, arithmetic arithmeticSetup logical
    (fun e member => equations _ e (assertion_member member))⟩

/-- The native arithmetic relation is complete for the structured equation relation.
    This theorem constructs the physical witness; lookup and execution completeness are separate. -/
theorem arithmetic_complete : Properties.Completeness
    (fun (logical : Nat → F) (_ : Unit) (physical : GKRAddress → F) => NativeArithmetic physical logical)
    (fun logical _ => EquationsHold logical) := by
  intro logical _ equations
  exact equations_realized equations

theorem arithmetic_iff (logical : Nat → F) :
    EquationsHold logical ↔ ∃ physical, NativeArithmetic physical logical :=
  ⟨equations_realized, fun ⟨_, accepted⟩ => equations_of_native accepted⟩

end Airbender.UnifiedReduced.Proth120.Completeness

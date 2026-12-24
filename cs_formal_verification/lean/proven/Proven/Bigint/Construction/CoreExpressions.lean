module
public import Proven.Bigint.OpIndex
public import Human.Helpers.Properties
public import Proven.CleanCore.Circuit.Operations
public import Human.Helpers.Core.BabyBearPrime

@[expose] public section
namespace Airbender.Bigint.Construction.Core
open scoped BigOperators
set_option warningAsError true
local notation "F" => ZMod babyBearModulus

def operationSum (w : Nat → F) : F := w 59 + w 60 + w 61 + w 62 + w 63 + w 64 + w 66

theorem execute_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨0, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 0 * (w 0 - 1) := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem control_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨1, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 59 + 2*w 60 + 4*w 61 + 8*w 62 + 16*w 63 + 32*w 64 + 64*w 65 + 128*w 66 - w 55 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem onehot_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨2, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = operationSum w * (operationSum w - 1) := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  unfold operationSum
  push_cast
  ring

theorem sum_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨83, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 210 - w 64 * (∑ i : Fin 16, w (67 + i.val)) - w 62 * (∑ i : Fin 16, w (147 + i.val)) := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  norm_num [Fin.sum_univ_succ]
  ring

theorem inverse_copy_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨84, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 213 - w 211 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem zero_copy_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨85, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 214 - w 212 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem zero_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨86, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 210 * w 214 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem inverse_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨87, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 210 * w 213 + w 214 - 1 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem equality_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨88, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 212 * (1 - w 98) - w 215 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem return_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨89, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 98 * (w 59 + w 60 + w 61 + w 66) + w 215 * w 64 + (1 - w 212) * w 62 - w 57 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

theorem high_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨90, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 58 := by
  op_index
  dsimp only [Expression.eval, Verification.environment]

theorem zero_bit_eval (setup : Table F (fields 3)) (w : Nat → F) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨115, by rw [constraint_count]; decide⟩).eval
      (Verification.environment w) = w 212 * (w 212 - 1) := by
  op_index
  dsimp only [Expression.eval, Verification.environment]
  push_cast
  ring

end Airbender.Bigint.Construction.Core

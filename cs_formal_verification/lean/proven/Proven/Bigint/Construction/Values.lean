module
public import Proven.Bigint.Construction.Data
public import Proven.Bigint.Shapes

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

local notation "F" => ZMod babyBearModulus

theorem execute_value (args : Arguments) : assignment args 0 = 1 := rfl

theorem left_value (args : Arguments) (i : Fin 16) :
    assignment args (Shapes.leftColumn i.val) = (left args i : F) := by
  fin_cases i <;> rfl

theorem right_value (args : Arguments) (i : Fin 16) :
    assignment args (39 + i.val) = (right args i : F) := by
  fin_cases i <;> rfl

theorem written_value (args : Arguments) (i : Fin 16) :
    assignment args (Shapes.writtenColumn i.val) = (written args i : F) := by
  fin_cases i <;> rfl

theorem additive_value (args : Arguments) (i : Fin 16) :
    assignment args (67 + i.val) = (additiveLimb args i : F) := by
  fin_cases i <;> rfl

theorem carry_value (args : Arguments) (i : Fin 16) :
    assignment args (83 + i.val) = (additiveCarry args (i.val + 1) : F) := by
  fin_cases i <;> rfl

theorem byte_values (args : Arguments) (i : Fin 16) :
    assignment args (99 + i.val) = ((left args i % 256 : Nat) : F) ∧
    assignment args (115 + i.val) = ((right args i % 256 : Nat) : F) := by
  constructor <;> fin_cases i <;> rfl

theorem product_value (args : Arguments) (i : Fin 32) :
    assignment args (131 + i.val) = (productLimb args i.val : F) := by
  fin_cases i <;> rfl

theorem high_product_value (args : Arguments) (i : Fin 16) :
    assignment args (147 + i.val) = (productLimb args (16 + i.val) : F) := by
  rw [show 147 + i.val = 131 + (16 + i.val) by omega, product_value args ⟨16 + i.val, by omega⟩]

theorem accumulator_value (args : Arguments) (i : Fin 31) :
    assignment args (163 + i.val) = (productAccumulator args i.val : F) := by
  fin_cases i <;> rfl

theorem selected_value (args : Arguments) (i : Fin 16) :
    assignment args (194 + i.val) = (selected args i : F) := by
  fin_cases i <;> rfl

theorem flag_value (args : Arguments) (i : Fin 8) :
    assignment args (59 + i.val) =
      (if i.val = 6 then (args.carry.toNat : F) else if i.val = args.operation.index then 1 else 0) := by
  fin_cases i
  all_goals cases operation : args.operation <;> cases carry : args.carry <;>
    simp [assignment, column, Operation.index, operation, carry]

theorem flag_nat_value (args : Arguments) (i : Nat) (bound : i < 8) :
    assignment args (59 + i) =
      (if i = 6 then (args.carry.toNat : F) else if i = args.operation.index then 1 else 0) :=
  flag_value args ⟨i,bound⟩

theorem input_carry_value (args : Arguments) : assignment args 65 = (args.carry.toNat : F) := rfl

theorem total_value (args : Arguments) : assignment args 210 = (total args : F) := rfl

theorem inverse_values (args : Arguments) :
    assignment args 211 = (total args : F)⁻¹ ∧ assignment args 213 = (total args : F)⁻¹ := ⟨rfl,rfl⟩

theorem zero_values (args : Arguments) :
    assignment args 212 = (isZero args : F) ∧ assignment args 214 = (isZero args : F) := ⟨rfl,rfl⟩

theorem mask_value (args : Arguments) : assignment args 55 =
    ((2 ^ args.operation.index + 64 * args.carry.toNat : Nat) : F) := rfl

theorem returned_value (args : Arguments) : assignment args 57 = (returned args : F) := rfl

theorem high_value (args : Arguments) : assignment args 58 = 0 := rfl

theorem last_carry_value (args : Arguments) : assignment args 98 = (additiveCarry args 16 : F) := rfl

theorem equal_value (args : Arguments) : assignment args 215 = (equalResult args : F) := rfl

theorem destination_values (args : Arguments) :
    assignment args 3 = ((args.destination.toNat % 65536 : Nat) : F) ∧
    assignment args 4 = ((args.destination.toNat / 65536 : Nat) : F) := ⟨rfl,rfl⟩

theorem source_pointer_values (args : Arguments) :
    assignment args 37 = ((args.sourcePointer.toNat % 65536 : Nat) : F) ∧
    assignment args 38 = ((args.sourcePointer.toNat / 65536 : Nat) : F) := ⟨rfl,rfl⟩

theorem invocation_values (args : Arguments) :
    assignment args 1 = ((args.time % 524288 : Nat) : F) ∧
    assignment args 2 = ((args.time / 524288 : Nat) : F) := ⟨rfl,rfl⟩

theorem previous_values (args : Arguments) (j : Fin 19) :
    assignment args (216 + 3 * j.val) = ((args.previous j % 524288 : Nat) : F) ∧
    assignment args (217 + 3 * j.val) = ((args.previous j / 524288 : Nat) : F) ∧
    assignment args (218 + 3 * j.val) = (Trace.Construction.Clock.borrow (args.previous j) (args.time + 2) : F) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

end Airbender.Bigint.Construction

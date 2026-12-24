module
public import Proven.Bigint.Construction.Values

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

/-- The actual merged range bank selects the constructed auxiliary or product
    limb for every operation. -/
theorem definition_equations (args : Arguments) (setup : Table F (fields 3)) (i : Fin 16) :
    ((FlatOperation.constraints (importedConstraints setup))[51 + i.val]'(by rw [constraint_count]; omega)).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [show (FlatOperation.constraints (importedConstraints setup))[51 + i.val]'(by rw [constraint_count]; omega) =
      Shapes.definitionExpr i.val from (Shapes.limb_shapes setup i).2.1, Shapes.definition_eval]
  rw [selected_value args i, additive_value args i, product_value args ⟨i.val, by omega⟩]
  rw [flag_nat_value args 0 (by decide), flag_nat_value args 1 (by decide), flag_nat_value args 2 (by decide),
    flag_nat_value args 3 (by decide), flag_nat_value args 4 (by decide), flag_nat_value args 5 (by decide),
    flag_nat_value args 7 (by decide)]
  cases operation : args.operation <;>
    norm_num [selected, Operation.product, Operation.index, operation]

/-- The actual write bank retains the left operand on equality, selects the
    requested half on multiplication, and uses the additive result otherwise. -/
theorem write_equations (args : Arguments) (setup : Table F (fields 3)) (i : Fin 16) :
    ((FlatOperation.constraints (importedConstraints setup))[67 + i.val]'(by rw [constraint_count]; omega)).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [show (FlatOperation.constraints (importedConstraints setup))[67 + i.val]'(by rw [constraint_count]; omega) =
      Shapes.writeExpr i.val from (Shapes.limb_shapes setup i).2.2, Shapes.write_eval]
  rw [additive_value args i, left_value args i, product_value args ⟨i.val, by omega⟩,
    high_product_value args i, written_value args i]
  rw [flag_nat_value args 0 (by decide), flag_nat_value args 1 (by decide), flag_nat_value args 2 (by decide),
    flag_nat_value args 3 (by decide), flag_nat_value args 4 (by decide), flag_nat_value args 5 (by decide),
    flag_nat_value args 7 (by decide)]
  cases operation : args.operation <;>
    norm_num [written, Operation.index, operation]

end Airbender.Bigint.Construction

module
public import Proven.Bigint.Construction.Native

@[expose] public section
namespace Airbender.Bigint.Construction.Witness
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Maximal operands, separate buffers and clocks near the native capacity. -/
def arguments (operation : Operation) (carry : Bool) : Arguments where
  operation := operation
  carry := carry
  destination := 4194304
  sourcePointer := 4194336
  left _ := 65535
  right _ := 65535
  time := 524288 * 524288 - 3
  previous _ := 524288 * 524288 - 4

theorem valid (operation : Operation) (carry : Bool) : Valid (arguments operation carry) := by
  constructor
  · change (4194304 : BitVec 32).toNat % 32 = 0
    decide
  · change (4194336 : BitVec 32).toNat % 32 = 0
    decide
  · change (524288 * 524288 - 3) % 4 = 1
    decide
  · change 524288 * 524288 - 3 + 2 < 524288 * 524288
    decide
  · intro i
    change 524288 * 524288 - 4 < 524288 * 524288 - 3 + 2
    decide

/-- Each opcode and carry choice admits an actual active native worker row. -/
theorem native_row (operation : Operation) (carry : Bool) :
    ∃ row : Compiler.WorkerCertificate, row.family = .bigint ∧
      row.assignment = assignment (arguments operation carry) ∧ row.assignment 0 = 1 := by
  exact ⟨native _ (valid operation carry), rfl, rfl, rfl⟩

end Airbender.Bigint.Construction.Witness

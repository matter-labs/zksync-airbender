module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Definitions
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressField

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem natural_boolean (n : Nat) (bit : n = 0 ∨ n = 1) : (n : F)*((n : F)-1) = 0 := by
  rcases bit with rfl | rfl <;> norm_num

theorem bool_boolean (bit : Bool) : (bit.toNat : F)*((bit.toNat : F)-1) = 0 := by
  cases bit <;> norm_num

def booleanColumns : List Nat := [4,10,11,12,35,36,41,62,63,64]

theorem assignment_boolean (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (output : BitVec 32) (i : Fin 68) (selected : i.val ∈ booleanColumns) :
    assignment mode s args output i.val*(assignment mode s args output i.val-1) = 0 := by
  fin_cases i
  all_goals norm_num [booleanColumns] at selected
  · norm_num [assignment,materialize,primary]
  · exact bool_boolean mode.store
  · exact bool_boolean mode.byte
  · exact bool_boolean mode.signed
  · exact natural_boolean _ (offset_bits args).1
  · exact natural_boolean _ (offset_bits args).2
  · exact natural_boolean _ (rom_bit args)
  · exact natural_boolean _ (Construction.Clock.borrow_boolean _ _)
  · exact natural_boolean _ (Construction.Clock.borrow_boolean _ _)
  · exact natural_boolean _ (Construction.Clock.borrow_boolean _ _)

def booleanIndices : List Nat := [0,34,35,36,37,38,39]

theorem booleans_zero (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) (i : Fin 43) (bit : i.val ∈ booleanIndices) :
    ((equations setup).get ⟨i.val,by change i.val < 43; exact i.isLt⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  fin_cases i
  all_goals norm_num [booleanIndices] at bit
  all_goals dsimp only [equations]
  all_goals op_index
  all_goals norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  · linear_combination assignment_boolean mode s args output ⟨4,by decide⟩ (by decide)
  · linear_combination assignment_boolean mode s args output ⟨10,by decide⟩ (by decide)
  · linear_combination assignment_boolean mode s args output ⟨11,by decide⟩ (by decide)
  · linear_combination assignment_boolean mode s args output ⟨12,by decide⟩ (by decide)
  · linear_combination assignment_boolean mode s args output ⟨35,by decide⟩ (by decide)
  · linear_combination assignment_boolean mode s args output ⟨36,by decide⟩ (by decide)
  · linear_combination assignment_boolean mode s args output ⟨41,by decide⟩ (by decide)

end Airbender.Compiler.CPUCompleteness.SubwordMemory

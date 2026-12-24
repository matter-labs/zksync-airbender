module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Model
public import Proven.SubwordMemory.OpIndex

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def equations (setup : Table F (fields 9)) : List (Airbender.Expression F) :=
  FlatOperation.constraints (Airbender.SubwordMemory.importedConstraints setup)

def definitionIndices : List Nat := [3,5,7,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]

theorem definitions_zero (setup : Table F (fields 9)) (w : Nat → F)
    (i : Fin 43) (defined : i.val ∈ definitionIndices) :
    ((equations setup).get ⟨i.val,by change i.val < 43; exact i.isLt⟩).eval (Verification.environment (materialize w)) = 0 := by
  fin_cases i
  all_goals norm_num [definitionIndices] at defined
  all_goals dsimp only [equations]
  all_goals op_index
  all_goals norm_num [Airbender.Expression.eval,Verification.environment,materialize,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  all_goals ring

end Airbender.Compiler.CPUCompleteness.SubwordMemory

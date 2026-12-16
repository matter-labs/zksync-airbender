module
public import Proven.Compiler.CPUCompleteness.MulDiv.Model
public import Proven.MulDiv.OpIndex

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def equations : List (Airbender.Expression F) :=
  FlatOperation.constraints (Airbender.MulDiv.importedConstraints (p := babyBearModulus))

def definitionIndices : List Nat := List.range' 1 21

theorem definitions_zero (w : Nat → F) (i : Fin 43) (defined : i.val ∈ definitionIndices) :
    (equations.get ⟨i.val,by change i.val < 43; exact i.isLt⟩).eval (Verification.environment (materialize w)) = 0 := by
  fin_cases i
  all_goals norm_num [definitionIndices] at defined
  all_goals dsimp only [equations]
  all_goals op_index
  all_goals norm_num [Airbender.Expression.eval,Verification.environment,materialize,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  all_goals ring

end Airbender.Compiler.CPUCompleteness.MulDiv

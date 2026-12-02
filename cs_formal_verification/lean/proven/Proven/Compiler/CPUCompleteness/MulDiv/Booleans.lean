module
public import Proven.Compiler.CPUCompleteness.MulDiv.Definitions
public import Proven.MulDiv.OpIndex

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem flag_boolean (mode : Mode) (i : Fin 4) :
    ((mode.flag i : Nat) : F)*(((mode.flag i : Nat) : F)-1) = 0 := by
  cases mode <;> fin_cases i <;> norm_num [Mode.flag]

theorem booleanZero0 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (equations.get ⟨0,by change 0 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  norm_num

theorem booleanZero36 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (equations.get ⟨36,by change 36 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination flag_boolean mode 0

theorem booleanZero37 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (equations.get ⟨37,by change 37 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination flag_boolean mode 1

theorem booleanZero38 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (equations.get ⟨38,by change 38 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination flag_boolean mode 2

theorem booleanZero39 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (equations.get ⟨39,by change 39 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination flag_boolean mode 3

def booleanIndices : List Nat := [0,36,37,38,39]

theorem booleans_zero (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 43) (bit : i.val ∈ booleanIndices) :
    (equations.get ⟨i.val,by change i.val < 43; exact i.isLt⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  fin_cases i
  all_goals norm_num [booleanIndices] at bit
  · exact booleanZero0 mode s args
  · exact booleanZero36 mode s args
  · exact booleanZero37 mode s args
  · exact booleanZero38 mode s args
  · exact booleanZero39 mode s args

end Airbender.Compiler.CPUCompleteness.MulDiv

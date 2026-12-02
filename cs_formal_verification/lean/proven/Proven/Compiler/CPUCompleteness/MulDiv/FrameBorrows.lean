module
public import Proven.Compiler.CPUCompleteness.MulDiv.Definitions

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem frameZero40 (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) :
    (equations.get ⟨40,by change 40 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have valid := s.valid .babyBear
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.borrowBoolean 0

theorem frameZero41 (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) :
    (equations.get ⟨41,by change 41 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have valid := s.valid .babyBear
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.borrowBoolean 1

theorem frameZero42 (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) :
    (equations.get ⟨42,by change 42 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have valid := s.valid .babyBear
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.borrowBoolean 2

end Airbender.Compiler.CPUCompleteness.MulDiv

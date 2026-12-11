module
public import Proven.Compiler.CPUCompleteness.MulDiv.Definitions

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem frameZero34 (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) :
    (equations.get ⟨34,by change 34 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have valid := s.valid .babyBear
  have law := valid.clockBoolean
  norm_num [Standard.Profile.clockSquare,Standard.Profile.clockInv,Standard.Profile.modulus,
    CircuitField.negInvPow,babyBearModulus] at law
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination law

theorem frameZero35 (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) :
    (equations.get ⟨35,by change 35 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have valid := s.valid .babyBear
  have law := valid.clockHigh
  norm_num [Standard.Profile.clockInv,Standard.Profile.modulus,CircuitField.negInvPow,babyBearModulus] at law
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination law

end Airbender.Compiler.CPUCompleteness.MulDiv

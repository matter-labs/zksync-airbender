module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Definitions
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressField

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem frameZero32 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨32,by change 32 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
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

theorem frameZero33 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨33,by change 33 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  have valid := s.valid .babyBear
  have law := valid.clockHigh
  norm_num [Standard.Profile.clockInv,Standard.Profile.modulus,CircuitField.negInvPow,babyBearModulus] at law
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination law

end Airbender.Compiler.CPUCompleteness.SubwordMemory

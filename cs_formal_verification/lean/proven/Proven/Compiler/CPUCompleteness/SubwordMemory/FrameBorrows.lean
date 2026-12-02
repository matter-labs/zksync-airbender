module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Definitions
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressField

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem frameZero40 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨40,by change 40 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  have valid := s.valid .babyBear
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.borrowBoolean 0

theorem frameZero41 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨41,by change 41 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  have valid := s.valid .babyBear
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.borrowBoolean 1

theorem frameZero42 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨42,by change 42 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  have valid := s.valid .babyBear
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.borrowBoolean 2

end Airbender.Compiler.CPUCompleteness.SubwordMemory

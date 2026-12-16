module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Booleans

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem addressZero4 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨4,by change 4 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  have bit := natural_boolean _ (carry_bits args).1
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  rw [helper_low,lowCarryField_nat]
  linear_combination -bit

theorem addressZero6 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨6,by change 6 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  have bit := natural_boolean _ (carry_bits args).2
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  rw [helper_high,highCarryField_nat]
  linear_combination -bit

end Airbender.Compiler.CPUCompleteness.SubwordMemory

module
public import Proven.Compiler.CPUCompleteness.MulDiv.Definitions

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem pc_carry (s : Modular.FrameConstruction.Parameters) :
    (-30720 : F)*(s.frame.pc.1+4-s.frame.nextPC.1) = s.frame.pcCarry := by
  have valid := s.valid .babyBear
  have inverse : (-30720 : F)*65536 = 1 := by decide +kernel
  linear_combination (-30720 : F)*valid.pcLow+s.frame.pcCarry*inverse

theorem frameZero32 (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) :
    (equations.get ⟨32,by change 32 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have valid := s.valid .babyBear
  have pc := pc_carry s
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.pcBoolean+((-30720 : F)*(s.frame.pc.1+4-s.frame.nextPC.1)+s.frame.pcCarry-1)*pc

theorem frameZero33 (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) :
    (equations.get ⟨33,by change 33 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have valid := s.valid .babyBear
  have pc := pc_carry s
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,assignment,materialize,primary,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination valid.pcHigh+pc

end Airbender.Compiler.CPUCompleteness.MulDiv

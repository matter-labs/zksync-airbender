module
public import Proven.Compiler.CPUCompleteness.MulDiv.ComparisonScalar

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem zero_divisor_equations (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (i : Fin 4) :
    (equations.get ⟨28+i.val,by have bound := i.isLt; change 28+i.val < 43; omega⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  fin_cases i
  all_goals dsimp only [equations]
  all_goals op_index
  all_goals norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  all_goals simp only [role45,role46,role49,role50,role51,role52,zero_division_mask]
  all_goals cases division : mode.division
  all_goals norm_num only [Bool.toNat_false,Nat.cast_zero,zero_mul,mul_zero,sub_self]
  all_goals by_cases zero : args.right.toNat = 0
  all_goals norm_num [zero,Bool.toNat_true,low_division mode args division,qword,rword,quotient,remainder,
    division,natWord,Word.ofBitVec,limbBase]

end Airbender.Compiler.CPUCompleteness.MulDiv

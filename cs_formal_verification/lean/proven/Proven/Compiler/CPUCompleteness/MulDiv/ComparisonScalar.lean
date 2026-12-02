module
public import Proven.Compiler.CPUCompleteness.MulDiv.Comparison

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem division_mask (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 55 = (mode.division.toNat : F) := by
  change ((mode.flag 2 : Nat) : F)+(mode.flag 3 : Nat) = _
  cases mode <;> norm_num [Mode.flag,Mode.division]

theorem zero_division_mask (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 44 = (mode.division.toNat : F)*(if args.right.toNat = 0 then 1 else 0) := by
  change (((mode.flag 2 : Nat) : F)+(mode.flag 3 : Nat))*(if args.right.toNat = 0 then 1 else 0) = _
  cases mode <;> norm_num [Mode.flag,Mode.division]

theorem comparison_borrow (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (-30720 : F)*(assignment mode s args 56-assignment mode s args 51+assignment mode s args 53) =
      (lowBorrow mode args : F) := by
  rw [role51,role53]
  exact comparison_low mode args

theorem comparisonZero26 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (equations.get ⟨26,by change 26 < 43; decide⟩).eval (Verification.environment (assignment mode s args)) = 0 := by
  have borrow := comparison_borrow mode s args
  have bit : (lowBorrow mode args : F)*((lowBorrow mode args : F)-1) = 0 := by
    rcases borrow_bit mode args with bit | bit <;> rw [bit] <;> norm_num
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  linear_combination bit+((-30720 : F)*(assignment mode s args 56-assignment mode s args 51+assignment mode s args 53)+
    (lowBorrow mode args : F)-1)*borrow

theorem comparisonZero27 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (equations.get ⟨27,by change 27 < 43; decide⟩).eval (Verification.environment (assignment mode s args)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  simp only [division_mask,zero_division_mask,role51,role52,role53,role54]
  cases division : mode.division
  · norm_num only [Bool.toNat_false,Nat.cast_zero,mul_zero,zero_mul,sub_zero,one_mul]
  · have high := comparison_high mode args division
    have borrow := comparison_low mode args
    norm_num only [Bool.toNat_true,Nat.cast_one,mul_one,one_mul]
    dsimp only [assignment,materialize,primary]
    linear_combination high-borrow

end Airbender.Compiler.CPUCompleteness.MulDiv

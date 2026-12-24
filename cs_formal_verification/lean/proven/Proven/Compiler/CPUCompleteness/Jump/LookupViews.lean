module
public import Proven.Compiler.CPUCompleteness.Jump.Views

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem fixed_view11 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.JumpBranch.sourceFields11 (project mode logical) = [logical 74+logical 75,logical 57,0,0,0,0,0,0,0,1] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields11,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view12 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.JumpBranch.sourceFields12 (project mode logical) = [logical 37,logical 58,0,0,0,0,0,0,0,5] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields12,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view13 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.JumpBranch.sourceFields13 (project mode logical) = [524288*logical 10+131072*logical 53+262144*logical 57+65536*logical 58+logical 60,logical 59,0,0,0,0,0,0,0,31] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields13,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view14 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.JumpBranch.sourceFields14 (project mode logical) = [logical 64,logical 56,logical 30,0,0,0,0,0,0,2] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields14,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

end Airbender.Compiler.CPUCompleteness.Jump

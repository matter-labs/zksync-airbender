module
public import Proven.Compiler.CPUCompleteness.Jump.Ranges

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem range_view0 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields0 (project mode logical) =
    [logical rangeVariables[0]] := by cases mode <;> rfl

theorem range_view1 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields1 (project mode logical) =
    [logical rangeVariables[1]] := by cases mode <;> rfl

theorem range_view2 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields2 (project mode logical) =
    [logical rangeVariables[2]] := by cases mode <;> rfl

theorem range_view15 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields15 (project mode logical) =
    [logical rangeVariables[3]] := by cases mode <;> rfl

theorem time_view3 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields3 (project mode logical) =
    [(timestampValues logical)[0]] := by
  cases mode <;> rfl

theorem time_view4 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields4 (project mode logical) =
    [(timestampValues logical)[1]] := by
  cases mode <;> rfl

theorem time_view5 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields5 (project mode logical) =
    [(timestampValues logical)[2]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields5,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view6 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields6 (project mode logical) =
    [(timestampValues logical)[3]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields6,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view7 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields7 (project mode logical) =
    [(timestampValues logical)[4]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields7,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view8 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields8 (project mode logical) =
    [(timestampValues logical)[5]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields8,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view9 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields9 (project mode logical) =
    [(timestampValues logical)[6]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields9,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view16 (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields16 (project mode logical) =
    [(timestampValues logical)[7]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields16,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

end Airbender.Compiler.CPUCompleteness.Jump

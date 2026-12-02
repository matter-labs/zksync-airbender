module
public import Proven.Compiler.CPUCompleteness.Shift.Ranges

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem range_view0 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields0 (project mode logical) =
    [logical rangeVariables[0]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields0,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,rangeVariables,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem range_view9 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields9 (project mode logical) =
    [logical rangeVariables[1]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields9,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,rangeVariables,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view1 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields1 (project mode logical) =
    [(timestampValues logical)[0]] := by
  cases mode <;> rfl

theorem time_view2 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields2 (project mode logical) =
    [(timestampValues logical)[1]] := by
  cases mode <;> rfl

theorem time_view3 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields3 (project mode logical) =
    [(timestampValues logical)[2]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields3,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view4 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields4 (project mode logical) =
    [(timestampValues logical)[3]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields4,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view5 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields5 (project mode logical) =
    [(timestampValues logical)[4]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields5,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view6 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields6 (project mode logical) =
    [(timestampValues logical)[5]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields6,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view7 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields7 (project mode logical) =
    [(timestampValues logical)[6]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields7,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view10 (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields10 (project mode logical) =
    [(timestampValues logical)[7]] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields10,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

end Airbender.Compiler.CPUCompleteness.Shift

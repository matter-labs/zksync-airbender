module
public import Proven.Compiler.CPUCompleteness.AddSub.Ranges

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem range_view0 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields0 (project logical) =
    [logical rangeVariables[0]] := rfl

theorem range_view1 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields1 (project logical) =
    [logical rangeVariables[1]] := rfl

theorem range_view2 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields2 (project logical) =
    [logical rangeVariables[2]] := rfl

theorem range_view3 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields3 (project logical) =
    [logical rangeVariables[3]] := rfl

theorem range_view4 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields4 (project logical) =
    [logical rangeVariables[4]] := rfl

theorem range_view13 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields13 (project logical) =
    [logical rangeVariables[5]] := rfl

theorem time_view5 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields5 (project logical) =
    [(timestampValues logical)[0]] := by
  rfl

theorem time_view6 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields6 (project logical) =
    [(timestampValues logical)[1]] := by
  rfl

theorem time_view7 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields7 (project logical) =
    [(timestampValues logical)[2]] := by
  norm_num [CPUWitnesses.AddSub.sourceFields7,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view8 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields8 (project logical) =
    [(timestampValues logical)[3]] := by
  norm_num [CPUWitnesses.AddSub.sourceFields8,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view9 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields9 (project logical) =
    [(timestampValues logical)[4]] := by
  norm_num [CPUWitnesses.AddSub.sourceFields9,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view10 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields10 (project logical) =
    [(timestampValues logical)[5]] := by
  norm_num [CPUWitnesses.AddSub.sourceFields10,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view11 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields11 (project logical) =
    [(timestampValues logical)[6]] := by
  norm_num [CPUWitnesses.AddSub.sourceFields11,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view14 (logical : Nat → F) : CPUWitnesses.AddSub.sourceFields14 (project logical) =
    [(timestampValues logical)[7]] := by
  norm_num [CPUWitnesses.AddSub.sourceFields14,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

end Airbender.Compiler.CPUCompleteness.AddSub

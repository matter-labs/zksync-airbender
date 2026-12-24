module
public import Proven.Compiler.CPUCompleteness.WordMemory.Ranges

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem range_view0 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields0 (project logical) =
    [logical rangeVariables[0]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields0,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,rangeVariables,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem range_view9 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields9 (project logical) =
    [logical rangeVariables[1]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields9,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,rangeVariables,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem range_view11 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields11 (project logical) =
    [logical rangeVariables[2]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields11,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,rangeVariables,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view1 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields1 (project logical) =
    [(timestampValues logical)[0]] := by
  rfl

theorem time_view2 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields2 (project logical) =
    [(timestampValues logical)[1]] := by
  rfl

theorem time_view3 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields3 (project logical) =
    [(timestampValues logical)[2]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields3,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view4 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields4 (project logical) =
    [(timestampValues logical)[3]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields4,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view5 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields5 (project logical) =
    [(timestampValues logical)[4]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields5,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view6 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields6 (project logical) =
    [(timestampValues logical)[5]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields6,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view7 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields7 (project logical) =
    [(timestampValues logical)[6]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields7,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

theorem time_view10 (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields10 (project logical) =
    [(timestampValues logical)[7]] := by
  norm_num [CPUWitnesses.WordMemory.sourceFields10,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,timestampValues,AddSub.timestampValues,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]; ring

end Airbender.Compiler.CPUCompleteness.WordMemory

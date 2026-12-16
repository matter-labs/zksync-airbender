module
public import Proven.Compiler.CPUCompleteness.MulDiv.Retained
public import Proven.Compiler.CPUWitnesses.MulDiv.Data

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def rangeValues (w : Nat → F) : Vector F 8 := #v[w 28,w 29,w 37,w 38,w 39,w 40,w 14,w 15]

def timeValues (w : Nat → F) : Vector F 8 :=
  #v[w 16,w 17,w 18-w 2+524288*w 65,w 19-w 3-w 65+524288,
    w 22-w 2+524288*w 66-1,w 23-w 3-w 66+524288,
    w 30-w 2+524288*w 67-2,w 31-w 3-w 67+524288]

theorem range_view0 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields0 w = [(rangeValues w)[0]] := rfl

theorem range_view1 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields1 w = [(rangeValues w)[1]] := rfl

theorem range_view2 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields2 w = [(rangeValues w)[2]] := rfl

theorem range_view3 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields3 w = [(rangeValues w)[3]] := rfl

theorem range_view4 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields4 w = [(rangeValues w)[4]] := rfl

theorem range_view5 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields5 w = [(rangeValues w)[5]] := rfl

theorem range_view6 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields6 w = [(rangeValues w)[6]] := rfl

theorem range_view21 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields21 w = [(rangeValues w)[7]] := rfl

theorem time_view7 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields7 w = [(timeValues w)[0]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields7,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view8 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields8 w = [(timeValues w)[1]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields8,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem time_view9 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields9 w = [(timeValues w)[2]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields9,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view10 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields10 w = [(timeValues w)[3]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields10,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view11 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields11 w = [(timeValues w)[4]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields11,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view12 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields12 w = [(timeValues w)[5]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields12,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view13 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields13 w = [(timeValues w)[6]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields13,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view22 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields22 w = [(timeValues w)[7]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields22,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem fixed_view14 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields14 w = [w 0,w 1,w 5,w 6,w 7,w 8,w 9,w 10+2*w 11+4*w 12+8*w 13,46] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields14,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view15 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields15 w = [w 24+w 25,w 32,0,0,0,0,0,0,1] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields15,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view16 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields16 w = [w 24,w 33,0,0,0,0,0,0,41] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields16,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view17 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields17 w = [w 25,w 34,0,0,0,0,0,0,41] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields17,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view18 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields18 w = [w 41,0,0,0,0,0,0,0,26] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields18,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view19 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields19 w = [w 42,0,0,0,0,0,0,0,26] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields19,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view20 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields20 w = [w 43,0,0,0,0,0,0,0,26] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields20,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view23 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields23 w = [w 49,w 60,0,0,0,0,0,0,41] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields23,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view24 (w : Nat → F) : CPUWitnesses.MulDiv.sourceFields24 w = [w 50,w 61,0,0,0,0,0,0,41] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.MulDiv.sourceFields24,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

end Airbender.Compiler.CPUCompleteness.MulDiv

module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Retained
public import Proven.Compiler.CPUWitnesses.SubwordMemory.Data

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def rangeValues (w : Nat → F) : Vector F 5 := #v[w 40,w 13,w 14,w 39,w 42]

def timeValues (w : Nat → F) : Vector F 8 :=
  #v[w 15,w 16,w 17-w 2+524288*w 62,w 18-w 3-w 62+524288,
    w 23-w 2+524288*w 63-1,w 24-w 3-w 63+524288,
    w 29-w 2+524288*w 64-2,w 30-w 3-w 64+524288]

theorem range_view0 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields0 w = [(rangeValues w)[0]] := rfl

theorem range_view1 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields1 w = [(rangeValues w)[1]] := rfl

theorem range_view2 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields2 w = [(rangeValues w)[2]] := rfl

theorem range_view11 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields11 w = [(rangeValues w)[3]] := rfl

theorem range_view12 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields12 w = [(rangeValues w)[4]] := rfl

theorem time_view3 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields3 w = [(timeValues w)[0]] := rfl

theorem time_view4 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields4 w = [(timeValues w)[1]] := rfl

theorem time_view5 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields5 w = [(timeValues w)[2]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.SubwordMemory.sourceFields5,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view6 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields6 w = [(timeValues w)[3]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.SubwordMemory.sourceFields6,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view7 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields7 w = [(timeValues w)[4]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.SubwordMemory.sourceFields7,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view8 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields8 w = [(timeValues w)[5]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.SubwordMemory.sourceFields8,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view9 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields9 w = [(timeValues w)[6]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.SubwordMemory.sourceFields9,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem time_view13 (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields13 w = [(timeValues w)[7]] := by
  norm_num [Int.cast_ofNat,Int.cast_negSucc,CPUWitnesses.SubwordMemory.sourceFields13,timeValues,
    Import.expression,Import.sum,Import.product,Import.constant,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  ring

theorem clear_view (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields14 w = [w 44,w 45,0,0,0,0,0,0,30] := by
  norm_num [CPUWitnesses.SubwordMemory.sourceFields14,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,Artifact.signedCoefficient,CircuitField.signedScalar,
    CircuitField.canonical,CircuitField.montgomeryInverse,CircuitField.babyBear,Coefficient.canonical,
    Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem data_view (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields15 w = [w 52,w 55,w 58,0,0,0,0,0,w 61] := by
  norm_num [CPUWitnesses.SubwordMemory.sourceFields15,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,Artifact.signedCoefficient,CircuitField.signedScalar,
    CircuitField.canonical,CircuitField.montgomeryInverse,CircuitField.babyBear,Coefficient.canonical,
    Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem decoder_view (w : Nat → F) : CPUWitnesses.SubwordMemory.sourceFields10 w = [w 0,w 1,w 5,w 6,w 7,w 8,w 9,w 10+2*w 11+4*w 12,46] := by
  norm_num [CPUWitnesses.SubwordMemory.sourceFields10,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,Artifact.signedCoefficient,CircuitField.signedScalar,
    CircuitField.canonical,CircuitField.montgomeryInverse,CircuitField.babyBear,Coefficient.canonical,
    Fp.ofNat,montgomeryInverse,babyBearModulus]

end Airbender.Compiler.CPUCompleteness.SubwordMemory

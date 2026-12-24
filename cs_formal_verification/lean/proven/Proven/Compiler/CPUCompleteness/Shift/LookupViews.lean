module
public import Proven.Compiler.CPUCompleteness.Shift.Views
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem fixed_view11 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.ShiftBinop.sourceFields11 (project mode logical) =
      [logical 83,logical 84,logical 85,0,0,0,0,0,0,logical 82] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields11,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view12 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.ShiftBinop.sourceFields12 (project mode logical) =
      [logical 87,logical 88,logical 89,logical 90,logical 91,logical 92,logical 93,logical 94,0,(if mode = .shift then logical 86 else (mode.nativeTag : F))] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields12,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view13 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.ShiftBinop.sourceFields13 (project mode logical) =
      [logical 96,logical 97,logical 98,logical 99,logical 100,logical 101,logical 102,logical 103,0,(if mode = .shift then logical 95 else (mode.nativeTag : F))] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields13,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view14 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.ShiftBinop.sourceFields14 (project mode logical) =
      [logical 105,logical 106,logical 107,logical 108,logical 109,logical 110,logical 111,logical 112,0,(if mode = .shift then logical 104 else (mode.nativeTag : F))] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields14,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_view15 (mode : Mode) (logical : Nat → F) :
    CPUWitnesses.ShiftBinop.sourceFields15 (project mode logical) =
      [logical 114,logical 115,logical 116,logical 117,logical 118,logical 119,logical 120,logical 121,0,(if mode = .shift then logical 113 else (mode.nativeTag : F))] := by
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields15,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

noncomputable def fixedFields (mode : Mode) (logical : Nat → F) (slot : Fin 5) : List F :=
  match slot.val with
  | 0 => CPUWitnesses.ShiftBinop.sourceFields11 (project mode logical)
  | 1 => CPUWitnesses.ShiftBinop.sourceFields12 (project mode logical)
  | 2 => CPUWitnesses.ShiftBinop.sourceFields13 (project mode logical)
  | 3 => CPUWitnesses.ShiftBinop.sourceFields14 (project mode logical)
  | _ => CPUWitnesses.ShiftBinop.sourceFields15 (project mode logical)

def sourcePool (logical : Nat → F) (slot : Fin 5) : Vector F 10 :=
  if slot.val = 0 then #v[logical 83,logical 84,logical 85,0,0,0,0,0,0,logical 82]
  else
    let first := 87+9*(slot.val-1)
    #v[logical first,logical (first+1),logical (first+2),logical (first+3),logical (first+4),
      logical (first+5),logical (first+6),logical (first+7),0,logical (first-1)]

def retag (mode : Mode) (slot : Fin 5) (row : Vector F 10) : Vector F 10 :=
  if slot.val = 0 then row else row.set 9 (if mode = .shift then row[9] else (mode.nativeTag : F))

theorem pool_view (logical : Nat → F) (slot : Fin 5) :
    (UnifiedReduced.Modular.FrameConstruction.pooledLookup .babyBear (fun _ => 0) slot).entry.toList.map
      (Expression.eval (Verification.environment logical)) = (sourcePool logical slot).toList := by
  fin_cases slot
  all_goals dsimp only [UnifiedReduced.Modular.FrameConstruction.pooledLookup,Vector.toList]
  all_goals op_index
  all_goals norm_num [sourcePool,Expression.eval,Verification.environment]

theorem fixed_view (mode : Mode) (logical : Nat → F) (slot : Fin 5) :
    fixedFields mode logical slot = (retag mode slot (sourcePool logical slot)).toList := by
  fin_cases slot
  · exact fixed_view11 mode logical
  · exact fixed_view12 mode logical
  · exact fixed_view13 mode logical
  · exact fixed_view14 mode logical
  · exact fixed_view15 mode logical

end Airbender.Compiler.CPUCompleteness.Shift

module
public import Proven.Compiler.CPUCompleteness.Shift.Views

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem payload_fields (a b c d e f g h i : F) :
    NativePublicSetup.payload (.pooled .shiftBinop) #v[a,b,c,d,e,f,g,h,i] = [a,b,c,d,e,f,g,h,i,46] := rfl

def decoderTag (mode : Mode) (logical : Nat → F) : F := if mode = .shift then logical 10 else mode.nativeTag

def nativeMask (mode : Mode) : F := if mode = .shift then 1 else 2

private theorem sum2 (f : Fin 2 → F) : (∑ i, f i) = f 0+f 1 := by simp [Fin.sum_univ_succ]

theorem decoder_query (mode : Mode) (logical : Nat → F) :
    nativeDecoderQuery Airbender.ShiftBinop.importedConstraintsTraceColumns
      Airbender.ShiftBinop.importedConstraintsDecoderColumns (project mode logical) =
      #v[logical 0,logical 1,logical 5,logical 6,logical 7,logical 8,logical 9,decoderTag mode logical,nativeMask mode] := by
  change (#v[project mode logical 0,project mode logical 1,project mode logical 5,
    project mode logical 6,project mode logical 7,project mode logical 8,project mode logical 9,
    project mode logical 10,∑ i : Fin 2, ((2^i.val : Nat) : F)*project mode logical (#[11,12][i.val])] : Vector F 9) = _
  rw [sum2]
  cases mode
  all_goals norm_num [project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,decoderTag,nativeMask,
    Expression.eval,Verification.environment]

theorem decoder_view (mode : Mode) (logical : Nat → F) : CPUWitnesses.ShiftBinop.sourceFields8 (project mode logical) =
    NativePublicSetup.payload (.pooled .shiftBinop)
      (nativeDecoderQuery Airbender.ShiftBinop.importedConstraintsTraceColumns
        Airbender.ShiftBinop.importedConstraintsDecoderColumns (project mode logical)) := by
  rw [decoder_query,payload_fields]
  cases mode
  all_goals norm_num [CPUWitnesses.ShiftBinop.sourceFields8,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.nativeTag,Mode.wideTag,decoderTag,nativeMask,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

end Airbender.Compiler.CPUCompleteness.Shift

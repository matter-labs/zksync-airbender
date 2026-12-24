module
public import Proven.Compiler.CPUCompleteness.Jump.Views

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem payload_fields (a b c d e f g h i : F) :
    NativePublicSetup.payload (.pooled .jumpBranchSlt) #v[a,b,c,d,e,f,g,h,i] = [a,b,c,d,e,f,g,h,i,46] := rfl

def nativeMask (mode : Mode) (logical : Nat → F) : F :=
  match mode with
  | .jal => 1+16*logical 25
  | .jalr => 2+16*logical 25
  | .slt => 4
  | .branch => 24

private theorem sum5 (f : Fin 5 → F) : (∑ i, f i) = f 0+f 1+f 2+f 3+f 4 := by
  norm_num [Fin.sum_univ_succ]
  ring

theorem decoder_query (mode : Mode) (logical : Nat → F) :
    nativeDecoderQuery Airbender.JumpBranchSlt.importedConstraintsTraceColumns
      Airbender.JumpBranchSlt.importedConstraintsDecoderColumns (project mode logical) =
      #v[logical 0,logical 1,logical 5,logical 6,logical 7,logical 8,logical 9,logical 10,nativeMask mode logical] := by
  change (#v[project mode logical 0,project mode logical 1,project mode logical 5,
    project mode logical 6,project mode logical 7,project mode logical 8,project mode logical 9,
    project mode logical 10,∑ i : Fin 5, ((2^i.val : Nat) : F)*project mode logical (#[11,12,13,14,15][i.val])] : Vector F 9) = _
  rw [sum5]
  cases mode
  all_goals norm_num [project,targetSymbol,indices,symbol,Mode.selector,nativeMask,Expression.eval,Verification.environment]

theorem decoder_view (mode : Mode) (logical : Nat → F) : CPUWitnesses.JumpBranch.sourceFields10 (project mode logical) =
    NativePublicSetup.payload (.pooled .jumpBranchSlt)
      (nativeDecoderQuery Airbender.JumpBranchSlt.importedConstraintsTraceColumns
        Airbender.JumpBranchSlt.importedConstraintsDecoderColumns (project mode logical)) := by
  rw [decoder_query,payload_fields]
  cases mode
  all_goals norm_num [CPUWitnesses.JumpBranch.sourceFields10,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,Mode.selector,nativeMask,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

end Airbender.Compiler.CPUCompleteness.Jump

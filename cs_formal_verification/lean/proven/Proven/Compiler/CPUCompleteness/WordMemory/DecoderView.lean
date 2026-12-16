module
public import Proven.Compiler.CPUCompleteness.WordMemory.Views

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem payload_fields (a b c d e f g h i : F) :
    NativePublicSetup.payload (.pooled .wordMemory) #v[a,b,c,d,e,f,g,h,i] = [a,b,c,d,e,f,g,i,46] := rfl

theorem decoder_query (logical : Nat → F) :
    nativeDecoderQuery Airbender.WordMemory.importedConstraintsTraceColumns
      Airbender.WordMemory.importedConstraintsDecoderColumns (project logical) =
      #v[logical 0,logical 1,logical 5,logical 6,logical 7,logical 8,logical 9,0,logical 29] := by
  norm_num [nativeDecoderQuery,Airbender.WordMemory.importedConstraintsTraceColumns,
    Airbender.WordMemory.importedConstraintsDecoderColumns,project,targetSymbol,indices,symbol,
    Expression.eval,Verification.environment,Fin.sum_univ_succ]

theorem decoder_view (logical : Nat → F) : CPUWitnesses.WordMemory.sourceFields8 (project logical) =
    NativePublicSetup.payload (.pooled .wordMemory)
      (nativeDecoderQuery Airbender.WordMemory.importedConstraintsTraceColumns
        Airbender.WordMemory.importedConstraintsDecoderColumns (project logical)) := by
  rw [decoder_query,payload_fields]
  norm_num [CPUWitnesses.WordMemory.sourceFields8,Import.expression,Import.sum,Import.product,Import.constant,
    Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

end Airbender.Compiler.CPUCompleteness.WordMemory

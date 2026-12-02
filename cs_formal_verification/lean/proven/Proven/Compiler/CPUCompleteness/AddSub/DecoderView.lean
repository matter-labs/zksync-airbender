module
public import Proven.Compiler.CPUCompleteness.AddSub.Program
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem payload_fields (a b c d e f g h i : F) :
    NativePublicSetup.payload (.pooled .addSub) #v[a,b,c,d,e,f,g,h,i] = [a,b,c,d,e,f,g,i] := by
  rfl

private theorem sum19 (f : Fin 19 → F) : (∑ i, f i) = f ⟨0,by decide⟩ + f ⟨1,by decide⟩ + f ⟨2,by decide⟩ + f ⟨3,by decide⟩ + f ⟨4,by decide⟩ + f ⟨5,by decide⟩ + f ⟨6,by decide⟩ + f ⟨7,by decide⟩ + f ⟨8,by decide⟩ + f ⟨9,by decide⟩ + f ⟨10,by decide⟩ + f ⟨11,by decide⟩ + f ⟨12,by decide⟩ + f ⟨13,by decide⟩ + f ⟨14,by decide⟩ + f ⟨15,by decide⟩ + f ⟨16,by decide⟩ + f ⟨17,by decide⟩ + f ⟨18,by decide⟩ := by
  norm_num [Fin.sum_univ_succ]
  ring

theorem decoder_view (logical : Nat → F) (inactive : ∀ i, 20 ≤ i → i < 30 → logical i = 0) :
    CPUWitnesses.AddSub.sourceFields12 (project logical) =
      NativePublicSetup.payload (.pooled .addSub)
        (nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
          UnifiedReduced.importedConstraintsDecoderColumns logical) := by
  unfold nativeDecoderQuery
  rw [payload_fields]
  have zero20 := inactive 20 (by decide) (by decide)
  have zero21 := inactive 21 (by decide) (by decide)
  have zero22 := inactive 22 (by decide) (by decide)
  have zero23 := inactive 23 (by decide) (by decide)
  have zero24 := inactive 24 (by decide) (by decide)
  have zero25 := inactive 25 (by decide) (by decide)
  have zero26 := inactive 26 (by decide) (by decide)
  have zero27 := inactive 27 (by decide) (by decide)
  have zero28 := inactive 28 (by decide) (by decide)
  have zero29 := inactive 29 (by decide) (by decide)
  norm_num [CPUWitnesses.AddSub.sourceFields12,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,
    UnifiedReduced.importedConstraintsTraceColumns,UnifiedReduced.importedConstraintsDecoderColumns,
    Fin.sum_univ_succ,zero20,zero21,zero22,zero23,zero24,zero25,zero26,zero27,zero28,zero29,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  change _ = ∑ x : Fin 19, ((2^x.val : Nat) : F)*logical (([11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List Nat)[x.val]'(by exact x.isLt))
  rw [sum19]
  norm_num [zero20,zero21,zero22,zero23,zero24,zero25,zero26,zero27,zero28,zero29]


end Airbender.Compiler.CPUCompleteness.AddSub

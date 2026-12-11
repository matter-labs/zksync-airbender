module
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Data
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

/-- Complete native source polynomial correspondence for this disjoint slice. -/
theorem part007 : SourceCorrespondence.sourceChecks sourceSlot
    (FlatOperation.constraints (WorkerConstraints.constraints .bigint))
    ((FullArithmeticNative.BigintCached.native.artifact.source.drop 105).take 15)
    (List.range' 105 15) = true := by kernel_rfl

end Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness

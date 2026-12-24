module
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Data
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

/-- Complete native source polynomial correspondence for this disjoint slice. -/
theorem part002b : SourceCorrespondence.sourceChecks sourceSlot
    (FlatOperation.constraints (WorkerConstraints.constraints .bigint))
    ((FullArithmeticNative.BigintCached.native.artifact.source.drop 37).take 8)
    (List.range' 37 8) = true := by kernel_rfl

end Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness

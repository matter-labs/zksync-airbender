module
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part002A
public import Proven.Compiler.WorkerSourceCompleteness.Bigint.Part002B

@[expose] public section
namespace Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

/-- Complete native source polynomial correspondence for this disjoint slice. -/
theorem part002 : SourceCorrespondence.sourceChecks sourceSlot
    (FlatOperation.constraints (WorkerConstraints.constraints .bigint))
    ((FullArithmeticNative.BigintCached.native.artifact.source.drop 30).take 15)
    (List.range' 30 15) = true := by
  exact SourceCorrespondence.sourceChecks_append part002a part002b

end Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness

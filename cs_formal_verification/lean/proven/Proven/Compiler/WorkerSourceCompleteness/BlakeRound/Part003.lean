module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.WorkerSourceCompleteness.BlakeRound.Data

@[expose] public section
namespace Airbender.Compiler.NativeExtension.BlakeRound.SourceCompleteness
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

/-- Complete native source polynomial correspondence for this disjoint slice. -/
theorem part003 : SourceCorrespondence.sourceChecks sourceSlot
    (FlatOperation.constraints (WorkerConstraints.constraints .blakeRound))
    ((FullArithmeticNative.BlakeRoundCached.native.artifact.source.drop 75).take 25)
    (List.range' 75 25) = true := by kernel_rfl

end Airbender.Compiler.NativeExtension.BlakeRound.SourceCompleteness

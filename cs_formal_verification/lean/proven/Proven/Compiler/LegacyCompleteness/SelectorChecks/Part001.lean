module
public import Proven.Compiler.LegacyCompleteness.SelectorChecks.Chains
public import Proven.KernelExact

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.SelectorChecks
open NativeWorkerLookups.Proofs
set_option maxRecDepth 32768

/-- This contiguous batch retains the native query order. -/
def batch001 : List NativeLookups.Selector :=
  ((LegacyCompleteness.Lookups.selectors).drop 16).take 16

/-- Every cache or copy expansion in this batch succeeds. -/
theorem resolved001 : batch001.all (fun selector =>
    match NativeLookups.select (Captures.Keccak.imported.circuit) selector with
    | .ok _ => true | .error _ => false) = true := by
  kernel_exact (resolved_all_eq (Captures.Keccak.imported.circuit) batch001).symm.trans
    (show NativeLookups.resolvedAll (Captures.Keccak.imported.circuit) batch001 = true from by kernel_rfl)

/-- Every selector in this batch has its actual native output group. -/
theorem grouped001 : batch001.all grouping = true := by kernel_rfl

end Airbender.Compiler.LegacyCompleteness.SelectorChecks

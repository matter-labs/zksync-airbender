module
public import Human.Compiler.LegacyCompleteness
public import Proven.Compiler.LegacyCompleteness.SelectorChecks
public import Proven.Compiler.Lookups.Tables.Common
public import Proven.KernelExact

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
set_option warningAsError true
set_option maxRecDepth 32768

def tableSelectors : List NativeLookups.Selector := [
  ⟨2, 17, 1, []⟩,
  ⟨0, 33, 1, [61]⟩
]

theorem tables : NativeLookups.TableSidesRead Captures.Keccak.imported.circuit :=
  NativeLookups.Proofs.Tables.tableSidesRead_of Captures.Keccak.imported.circuit tableSelectors
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem metadata : SelectorClaims Lookups.selectors := by
  refine ⟨?_,?_,?_,?_⟩
  · kernel_exact SelectorChecks.covered
  · kernel_exact SelectorChecks.all_resolved
  · kernel_exact SelectorChecks.grouped
  · kernel_exact tables

end Airbender.Compiler.LegacyCompleteness

module
public import Proven.Compiler.WorkerSelectors.Assemble
public import Proven.Compiler.LegacyCompleteness.SelectorChecks.Part000
public import Proven.Compiler.LegacyCompleteness.SelectorChecks.Part001
public import Proven.Compiler.LegacyCompleteness.SelectorChecks.Part002
public import Proven.Compiler.LegacyCompleteness.SelectorChecks.Part003
public import Proven.Compiler.LegacyCompleteness.SelectorChecks.Part004

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.SelectorChecks
open NativeWorkerLookups.Proofs
set_option maxRecDepth 32768

/-- The contiguous batches cover every native query selector. -/
theorem batches : LegacyCompleteness.Lookups.selectors = ([batch000, batch001, batch002, batch003, batch004]).flatten := by kernel_rfl

/-- Each worker selector belongs to its actual public native output chain. -/
theorem grouped :
    NativeLookups.groupsAgree (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) = true := by
  have accepted : AllBatches grouping [batch000, batch001, batch002, batch003, batch004] :=
    by
    refine ⟨?_, ?_, ?_, ?_, ?_, True.intro⟩
    · kernel_exact grouped000
    · kernel_exact grouped001
    · kernel_exact grouped002
    · kernel_exact grouped003
    · kernel_exact grouped004
  rw [groups_agree_of_chains chain_groups]
  kernel_exact (congrArg (fun values : List NativeLookups.Selector => values.all grouping) batches).trans
    (flatten_all grouping [batch000, batch001, batch002, batch003, batch004] accepted)

end Airbender.Compiler.LegacyCompleteness.SelectorChecks

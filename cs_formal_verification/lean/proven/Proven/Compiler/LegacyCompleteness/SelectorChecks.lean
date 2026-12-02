module
public import Proven.Compiler.WorkerSelectors.Assemble
public import Proven.Compiler.LegacyCompleteness.SelectorChecks.Grouped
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

theorem covered : NativeLookups.queryLocators Captures.Keccak.imported.circuit =
    .ok (Lookups.selectors.map fun s => (s.gate,s.operand)) := by
  unfold NativeLookups.queryLocators NativeLookups.locators
  rw [compiled_gates_toList]
  kernel_rfl

theorem all_resolved : Lookups.selectors.all (fun selector =>
    match NativeLookups.select Captures.Keccak.imported.circuit selector with | .ok _ => true | .error _ => false) = true := by
  let predicate := fun selector =>
    match NativeLookups.select Captures.Keccak.imported.circuit selector with | .ok _ => true | .error _ => false
  have accepted : AllBatches predicate [batch000,batch001,batch002,batch003,batch004] :=
    by
    refine ⟨?_,?_,?_,?_,?_,True.intro⟩
    · kernel_exact resolved000
    · kernel_exact resolved001
    · kernel_exact resolved002
    · kernel_exact resolved003
    · kernel_exact resolved004
  kernel_exact (congrArg (fun values : List NativeLookups.Selector => values.all predicate) batches).trans
    (flatten_all predicate [batch000,batch001,batch002,batch003,batch004] accepted)

end Airbender.Compiler.LegacyCompleteness.SelectorChecks

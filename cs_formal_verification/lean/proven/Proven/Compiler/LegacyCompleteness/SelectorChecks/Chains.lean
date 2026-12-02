module
public import Proven.Compiler.WorkerSelectors.Common
public import Proven.Compiler.LegacyCompleteness.Selectors

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.SelectorChecks
open NativeWorkerLookups.Proofs
set_option maxRecDepth 32768

/-- Each operand of a public lookup chain with the group of its output, in output and chain order. -/
def chains : List ((Nat × Nat) × Fin 3) := [((22, 0), 2), ((22, 1), 2), ((21, 0), 2), ((21, 1), 2), ((24, 0), 2), ((24, 1), 2), ((23, 0), 2), ((23, 1), 2), ((18, 0), 2), ((18, 1), 2), ((17, 0), 2), ((17, 1), 2), ((20, 0), 2), ((20, 1), 2), ((19, 0), 2), ((19, 1), 2), ((30, 0), 2), ((30, 1), 2), ((29, 0), 2), ((29, 1), 2), ((31, 0), 2), ((31, 1), 2), ((250, 0), 2), ((26, 0), 2), ((26, 1), 2), ((25, 0), 2), ((25, 1), 2), ((28, 0), 2), ((28, 1), 2), ((27, 0), 2), ((27, 1), 2), ((53, 0), 0), ((53, 1), 0), ((52, 0), 0), ((52, 1), 0), ((49, 0), 0), ((49, 1), 0), ((48, 0), 0), ((48, 1), 0), ((51, 0), 0), ((51, 1), 0), ((50, 0), 0), ((50, 1), 0), ((37, 0), 0), ((37, 1), 0), ((36, 0), 0), ((36, 1), 0), ((39, 0), 0), ((39, 1), 0), ((38, 0), 0), ((38, 1), 0), ((33, 0), 0), ((33, 1), 0), ((35, 0), 0), ((35, 1), 0), ((34, 0), 0), ((34, 1), 0), ((45, 0), 0), ((45, 1), 0), ((44, 0), 0), ((44, 1), 0), ((47, 0), 0), ((47, 1), 0), ((46, 0), 0), ((46, 1), 0), ((41, 0), 0), ((41, 1), 0), ((40, 0), 0), ((40, 1), 0), ((43, 0), 0), ((43, 1), 0), ((42, 0), 0), ((42, 1), 0)]

/-- The kernel follows the actual native chains to these operands and groups. -/
theorem chain_groups : NativeLookups.chainGroups (Captures.Keccak.imported.circuit) = .ok chains := by
  unfold NativeLookups.chainGroups
  rw [compiled_gates_toList]
  kernel_rfl

/-- A selector has the group of the one chain that contains its operand. -/
def grouping (selector : NativeLookups.Selector) : Bool :=
  (chains.filter (fun entry => entry.1 == (selector.gate, selector.operand))).map Prod.snd == [selector.group]

end Airbender.Compiler.LegacyCompleteness.SelectorChecks

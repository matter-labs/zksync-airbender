module
public import Proven.Compiler.LegacyCompleteness.Lookups.Source
public import Proven.Compiler.LegacyCompleteness.Lookups.Members001
public import Proven.Compiler.LegacyCompleteness.Lookups.Members004
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields002
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields003
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields008

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- Exact native matching supplies every lookup in this source segment. -/
theorem lookups004 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∀ query ∈ queries004, query.Contains (Verification.environment logical) :=
  (all_cons ((refinement22 physical logical agreement).mpr (member22 physical arguments)) (all_cons ((refinement23 physical logical agreement).mpr (member23 physical arguments)) (all_cons ((refinement24 physical logical agreement).mpr (member24 physical arguments)) (all_cons ((refinement25 physical logical agreement).mpr (member25 physical arguments)) (all_cons ((refinement26 physical logical agreement).mpr (member26 physical arguments)) (all_cons ((refinement27 physical logical agreement).mpr (member27 physical arguments)) (all_cons ((refinement28 physical logical agreement).mpr (member28 physical arguments)) (all_cons ((refinement70 physical logical agreement).mpr (member70 physical arguments)) (by intro value member; cases member)))))))))

end Airbender.Compiler.LegacyCompleteness.Lookups

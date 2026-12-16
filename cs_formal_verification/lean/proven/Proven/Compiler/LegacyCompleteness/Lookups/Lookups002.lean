module
public import Proven.Compiler.LegacyCompleteness.Lookups.Source
public import Proven.Compiler.LegacyCompleteness.Lookups.Members000
public import Proven.Compiler.LegacyCompleteness.Lookups.Members003
public import Proven.Compiler.LegacyCompleteness.Lookups.Members004
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields000
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields007
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields008

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- Exact native matching supplies every lookup in this source segment. -/
theorem lookups002 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∀ query ∈ queries002, query.Contains (Verification.environment logical) :=
  (all_cons ((refinement60 physical logical agreement).mpr (member60 physical arguments)) (all_cons ((refinement61 physical logical agreement).mpr (member61 physical arguments)) (all_cons ((refinement62 physical logical agreement).mpr (member62 physical arguments)) (all_cons ((refinement63 physical logical agreement).mpr (member63 physical arguments)) (all_cons ((refinement64 physical logical agreement).mpr (member64 physical arguments)) (all_cons ((refinement65 physical logical agreement).mpr (member65 physical arguments)) (all_cons ((refinement66 physical logical agreement).mpr (member66 physical arguments)) (all_cons ((refinement67 physical logical agreement).mpr (member67 physical arguments)) (all_cons ((refinement68 physical logical agreement).mpr (member68 physical arguments)) (all_cons ((refinement69 physical logical agreement).mpr (member69 physical arguments)) (all_cons ((refinement0 physical logical agreement).mpr (member0 physical arguments)) (all_cons ((refinement1 physical logical agreement).mpr (member1 physical arguments)) (all_cons ((refinement2 physical logical agreement).mpr (member2 physical arguments)) (all_cons ((refinement3 physical logical agreement).mpr (member3 physical arguments)) (all_cons ((refinement4 physical logical agreement).mpr (member4 physical arguments)) (all_cons ((refinement5 physical logical agreement).mpr (member5 physical arguments)) (by intro value member; cases member)))))))))))))))))

end Airbender.Compiler.LegacyCompleteness.Lookups

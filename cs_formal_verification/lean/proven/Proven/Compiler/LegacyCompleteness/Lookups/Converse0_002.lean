module
public import Proven.Compiler.LegacyCompleteness.Lookups.Source
public import Proven.Compiler.LegacyCompleteness.Lookups.Tuples
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields007
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields008

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards61 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand61.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement61 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 33) (by change 33 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards62 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand62.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement62 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 34) (by change 34 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards63 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand63.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement63 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 35) (by change 35 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards64 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand64.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement64 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 36) (by change 36 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards65 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand65.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement65 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 37) (by change 37 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards66 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand66.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement66 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 38) (by change 38 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards67 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand67.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement67 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 39) (by change 39 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards68 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand68.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement68 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 40) (by change 40 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards69 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand69.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement69 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 41) (by change 41 < 72; decide)

/-- Each tuple in this native segment has an interpreted public row. -/
theorem converse0_002 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∀ values ∈ tuple0_002 physical, ∃ index, values = LegacyCompleteness.rows 0 index :=
  (all_cons (backwards61 physical logical agreement holds) (all_cons (backwards62 physical logical agreement holds) (all_cons (backwards63 physical logical agreement holds) (all_cons (backwards64 physical logical agreement holds) (all_cons (backwards65 physical logical agreement holds) (all_cons (backwards66 physical logical agreement holds) (all_cons (backwards67 physical logical agreement holds) (all_cons (backwards68 physical logical agreement holds) (all_cons (backwards69 physical logical agreement holds) (by intro value member; cases member))))))))))

end Airbender.Compiler.LegacyCompleteness.Lookups

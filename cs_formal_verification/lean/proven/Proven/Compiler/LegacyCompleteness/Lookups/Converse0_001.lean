module
public import Proven.Compiler.LegacyCompleteness.Lookups.Source
public import Proven.Compiler.LegacyCompleteness.Lookups.Tuples
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields005
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields006
public import Proven.Compiler.LegacyCompleteness.Lookups.Fields007

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards45 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand45.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement45 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 17) (by change 17 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards46 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand46.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement46 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 18) (by change 18 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards47 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand47.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement47 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 19) (by change 19 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards48 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand48.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement48 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 20) (by change 20 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards49 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand49.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement49 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 21) (by change 21 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards50 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand50.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement50 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 22) (by change 22 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards51 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand51.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement51 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 23) (by change 23 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards52 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand52.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement52 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 24) (by change 24 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards53 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand53.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement53 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 25) (by change 25 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards54 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand54.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement54 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 26) (by change 26 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards55 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand55.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement55 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 27) (by change 27 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards56 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand56.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement56 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 28) (by change 28 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards57 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand57.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement57 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 29) (by change 29 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards58 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand58.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement58 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 30) (by change 30 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards59 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand59.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement59 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 31) (by change 31 < 72; decide)

/-- Accepted description lookups supply the native tuple at its actual placement. -/
theorem backwards60 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∃ index, operand60.input.fields physical = LegacyCompleteness.rows 0 index := by
  apply (refinement60 physical logical agreement).mp
  apply (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  rw [source_binding]
  exact List.getElem_mem (l := sourceQueries) (n := 32) (by change 32 < 72; decide)

/-- Each tuple in this native segment has an interpreted public row. -/
theorem converse0_001 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows))) :
    ∀ values ∈ tuple0_001 physical, ∃ index, values = LegacyCompleteness.rows 0 index :=
  (all_cons (backwards45 physical logical agreement holds) (all_cons (backwards46 physical logical agreement holds) (all_cons (backwards47 physical logical agreement holds) (all_cons (backwards48 physical logical agreement holds) (all_cons (backwards49 physical logical agreement holds) (all_cons (backwards50 physical logical agreement holds) (all_cons (backwards51 physical logical agreement holds) (all_cons (backwards52 physical logical agreement holds) (all_cons (backwards53 physical logical agreement holds) (all_cons (backwards54 physical logical agreement holds) (all_cons (backwards55 physical logical agreement holds) (all_cons (backwards56 physical logical agreement holds) (all_cons (backwards57 physical logical agreement holds) (all_cons (backwards58 physical logical agreement holds) (all_cons (backwards59 physical logical agreement holds) (all_cons (backwards60 physical logical agreement holds) (by intro value member; cases member)))))))))))))))))

end Airbender.Compiler.LegacyCompleteness.Lookups

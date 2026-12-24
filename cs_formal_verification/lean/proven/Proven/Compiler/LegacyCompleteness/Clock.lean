module
public import Proven.NonVacuous.KeccakSpan.Row
public import Proven.KernelRfl
public import Proven.Trace.Construction.WorkerClockTransport

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness.Clock
open Arithmetic NonVacuous NonVacuous.KeccakSpan Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
local notation "F" => ZMod babyBearModulus

def baseline (x : RowInput) : RowInput := {x with invocation := 1,previous := fun _ => 0}

def assignment (x : RowInput) : Nat → F :=
  WorkerClock.assignment 222 14 x.invocation x.previous (KeccakSpan.RowInput.assignment (baseline x))

theorem body (x : RowInput)
    (reads : ∀ lane < 6, ∀ j < 4, x.read lane j < 65536)
    (pointer : x.pointer.lo < 65536 ∧ x.pointer.hi < 65536 ∧ x.pointer.lo%256 = 0) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment x))
      (Keccak.importedConstraints (Keccak.setupTable Keccak.Controller.rows)) := by
  have valid : (baseline x).Valid := ⟨reads,pointer,(by intro port _; change 0 < 3; decide),rfl,by change 3 < 524288; decide⟩
  have base := KeccakSpan.holds (p := babyBearModulus) (baseline x) valid rfl
  have holds := Verification.holds_of_sublist base (List.sublist_append_left _ _)
  have facts := FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have shape : FlatOperation.constraints (Keccak.importedConstraints (Keccak.setupTable (p := babyBearModulus) Keccak.Controller.rows)) =
        (FlatOperation.constraints (Keccak.importedConstraints (Keccak.setupTable (p := babyBearModulus) Keccak.Controller.rows))).take 173 ++
        (List.range 14).map (fun j => Templates.flag (222+3*j+2)) := by kernel_rfl
    intro e member
    rw [shape] at member
    rcases List.mem_append.mp member with member | member
    · apply WorkerClock.assertions_frame 222 14 x.invocation x.previous _ _ (by kernel_rfl)
        (fun q present => facts.1 q (List.mem_of_mem_take present)) e member
    · obtain ⟨j,inside,rfl⟩ := List.mem_map.mp member
      exact WorkerClock.borrow_assert 222 14 x.invocation x.previous _ j (List.mem_range.mp inside) (by decide)
  · have checked : (FlatOperation.lookups (Keccak.importedConstraints (Keccak.setupTable (p := babyBearModulus) Keccak.Controller.rows))).all
        (WorkerClock.lookupScope 222 14) = true := by kernel_rfl
    intro q member
    exact WorkerClock.lookup_frame 222 14 x.invocation x.previous _ q
      (List.all_eq_true.mp checked q member) (facts.2 q member)

theorem timestamps (x : RowInput)
    (pointer : x.pointer.lo < 65536 ∧ x.pointer.hi < 65536 ∧ x.pointer.lo%256 = 0)
    (aligned : x.invocation%4 = 1) (fits : x.invocation+2 < 524288*524288)
    (previous : ∀ j < 14, x.previous j < x.invocation+2) :
    ∀ i (h : i < (FlatOperation.lookups (Keccak.importedConstraintsTimestampLookups (p := babyBearModulus))).length),
      ((FlatOperation.lookups (Keccak.importedConstraintsTimestampLookups (p := babyBearModulus))).get ⟨i,h⟩).Contains
        (Verification.environment (assignment x)) := by
  have clocks (j : Nat) (inside : j < 14) := WorkerClock.port_clocks 222 14 x.invocation x.previous
    (KeccakSpan.RowInput.assignment (p := babyBearModulus) (baseline x)) j inside (by decide) aligned fits (previous j inside)
  intro i bound
  have small : i < 30 := bound
  interval_cases i <;> op_index
  · have low := Nat.mod_lt x.invocation (by decide : 0 < 524288)
    have residue : x.invocation%524288%4 = 1 := by omega
    refine range_of_eval (n := (x.invocation%524288)/4) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    have head : assignment x 1 = ((x.invocation%524288 : Nat) : F) := rfl
    have active : assignment x 0 = 1 := rfl
    simp only [Expression.eval,Verification.environment,head,active]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    have equation : x.invocation%524288 = 1+4*((x.invocation%524288)/4) := by omega
    have cast := congrArg (fun n : Nat => (n : F)) equation
    push_cast at cast
    unfold babyBearModulus at cast ⊢
    linear_combination (norm := ring_nf) (1509949441 : F)*cast
    reduce_mod_char
  · exact (clocks 0 (by decide)).1
  · exact (clocks 0 (by decide)).2
  · exact (clocks 1 (by decide)).1
  · exact (clocks 1 (by decide)).2
  · exact (clocks 2 (by decide)).1
  · exact (clocks 2 (by decide)).2
  · exact (clocks 3 (by decide)).1
  · exact (clocks 3 (by decide)).2
  · exact (clocks 4 (by decide)).1
  · exact (clocks 4 (by decide)).2
  · exact (clocks 5 (by decide)).1
  · exact (clocks 5 (by decide)).2
  · exact (clocks 6 (by decide)).1
  · exact (clocks 6 (by decide)).2
  · exact (clocks 7 (by decide)).1
  · exact (clocks 7 (by decide)).2
  · exact (clocks 8 (by decide)).1
  · exact (clocks 8 (by decide)).2
  · exact (clocks 9 (by decide)).1
  · exact (clocks 9 (by decide)).2
  · exact (clocks 10 (by decide)).1
  · exact (clocks 10 (by decide)).2
  · exact (clocks 11 (by decide)).1
  · exact (clocks 11 (by decide)).2
  · exact (clocks 12 (by decide)).1
  · exact (clocks 12 (by decide)).2
  · exact (clocks 13 (by decide)).1
  · exact (clocks 13 (by decide)).2
  · have alignedPointer := pointer.2.2
    have boundedPointer := pointer.1
    refine range_of_eval (n := x.pointer.lo/256) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    have address : assignment x 13 = (x.pointer.lo : F) := rfl
    simp only [Expression.eval,Verification.environment,address]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    have equation : x.pointer.lo = 256*(x.pointer.lo/256) := by omega
    have cast := congrArg (fun n : Nat => (n : F)) equation
    push_cast at cast
    unfold babyBearModulus at cast ⊢
    linear_combination (norm := ring_nf) (-7864320 : F)*cast
    reduce_mod_char

theorem holds (x : RowInput)
    (reads : ∀ lane < 6, ∀ j < 4, x.read lane j < 65536)
    (pointer : x.pointer.lo < 65536 ∧ x.pointer.hi < 65536 ∧ x.pointer.lo%256 = 0)
    (aligned : x.invocation%4 = 1) (fits : x.invocation+2 < 524288*524288)
    (previous : ∀ j < 14, x.previous j < x.invocation+2) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment x))
      (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows)) := by
  refine Verification.holds_append (body x reads pointer) (holds_of_get ?_ (timestamps x pointer aligned fits previous))
  intro i bound
  change i < 0 at bound
  omega

end Airbender.Compiler.LegacyCompleteness.Clock

module
public import Proven.Compiler.WorkerWitnesses.SplitParameterized
public import Proven.Trace.Construction.WorkerClockTransport

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.Parity
open Arithmetic NonVacuous NonVacuous.KeccakSplitSpan Trace.Construction Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
local notation "F" => ZMod babyBearModulus

def baseline (x : RowInput) : RowInput := {x with invocation := 1,previous := fun _ => 0}

def assignment (x : RowInput) : Nat → F :=
  WorkerClock.assignment 123 14 x.invocation x.previous (KeccakSplitSpan.Parity.assignment (baseline x))

theorem body (x : RowInput)
    (call : x.call < 361) (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (words : ∀ j < portCount x.call, (x.read j).Bounded)
    (kind : kindAt x.call = .columnParity) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment x))
      (ColumnParity.importedConstraints ColumnParity.setup) := by
  have valid : (baseline x).Valid := ⟨call,pointer,words,rfl,by change 3 < 524288; decide⟩
  have base := KeccakSplitSpan.Parity.holds (p := babyBearModulus) (baseline x) valid kind (by intro j _; change 0 < 3; decide) rfl
  have holds := Verification.holds_of_sublist base (List.sublist_append_left _ _)
  have facts := FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have shape : FlatOperation.constraints (ColumnParity.importedConstraints (ColumnParity.setup (p := babyBearModulus))) =
        (FlatOperation.constraints (ColumnParity.importedConstraints (ColumnParity.setup (p := babyBearModulus)))).take 6 ++
        (List.range 14).map (fun j => Templates.flag (123+3*j+2)) := by kernel_rfl
    intro e member
    rw [shape] at member
    rcases List.mem_append.mp member with member | member
    · apply WorkerClock.assertions_frame 123 14 x.invocation x.previous _ _ (by kernel_rfl)
        (fun q present => facts.1 q (List.mem_of_mem_take present)) e member
    · obtain ⟨j,inside,rfl⟩ := List.mem_map.mp member
      exact WorkerClock.borrow_assert 123 14 x.invocation x.previous _ j (List.mem_range.mp inside) (by decide)
  · have checked : (FlatOperation.lookups (ColumnParity.importedConstraints (ColumnParity.setup (p := babyBearModulus)))).all
        (WorkerClock.lookupScope 123 14) = true := by kernel_rfl
    intro q member
    exact WorkerClock.lookup_frame 123 14 x.invocation x.previous _ q
      (List.all_eq_true.mp checked q member) (facts.2 q member)

theorem timestamps (x : RowInput)
    (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (aligned : x.invocation%4 = 1) (fits : x.invocation+2 < 524288*524288)
    (previous : ∀ j < 14, x.previous j < x.invocation+2) :
    ∀ i (h : i < (FlatOperation.lookups (ColumnParity.importedConstraintsTimestampLookups (p := babyBearModulus))).length),
      ((FlatOperation.lookups (ColumnParity.importedConstraintsTimestampLookups (p := babyBearModulus))).get ⟨i,h⟩).Contains
        (Verification.environment (assignment x)) := by
  have clocks (j : Nat) (inside : j < 14) := WorkerClock.port_clocks 123 14 x.invocation x.previous
    (KeccakSplitSpan.Parity.assignment (p := babyBearModulus) (baseline x)) j inside (by decide) aligned fits (previous j inside)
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
  · have alignedPointer := pointer.2
    have boundedPointer := pointer.1
    simp only [Word.Bounded,limbBase] at boundedPointer
    refine range_of_eval (n := (x.read 1).lo/256) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    have address : assignment x 13 = ((x.read 1).lo : F) := rfl
    simp only [Expression.eval,Verification.environment,address]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    have equation : (x.read 1).lo = 256*((x.read 1).lo/256) := by omega
    have cast := congrArg (fun n : Nat => (n : F)) equation
    push_cast at cast
    unfold babyBearModulus at cast ⊢
    linear_combination (norm := ring_nf) (-7864320 : F)*cast
    reduce_mod_char

theorem holds (x : RowInput)
    (call : x.call < 361) (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (words : ∀ j < portCount x.call, (x.read j).Bounded) (kind : kindAt x.call = .columnParity)
    (aligned : x.invocation%4 = 1) (fits : x.invocation+2 < 524288*524288)
    (previous : ∀ j < 14, x.previous j < x.invocation+2) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment x))
      (ColumnParity.clockConstraints ColumnParity.setup) := by
  refine Verification.holds_append (body x call pointer words kind) (holds_of_get ?_ (timestamps x pointer aligned fits previous))
  intro i bound
  change i < 0 at bound
  omega

theorem equations (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (ColumnParity.clockConstraints ColumnParity.setup)) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (Circuit.equations Captures.KeccakColumnParity.imported.circuit) := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have same : FlatOperation.constraints (ColumnParity.clockConstraints (ColumnParity.setup (p := babyBearModulus))) =
        FlatOperation.constraints (Circuit.equations Captures.KeccakColumnParity.imported.circuit) := by kernel_rfl
    rw [←same]
    exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).1
  · have empty : FlatOperation.lookups (Circuit.equations (p := babyBearModulus) Captures.KeccakColumnParity.imported.circuit) = [] := by kernel_rfl
    intro q member
    rw [empty] at member
    cases member

/-- Arbitrary canonical payloads and full two-limb predecessor clocks construct
    the actual cached parity gates, placements and native lookup argument. -/
noncomputable def native (x : RowInput)
    (call : x.call < 361) (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (words : ∀ j < portCount x.call, (x.read j).Bounded) (kind : kindAt x.call = .columnParity)
    (aligned : x.invocation%4 = 1) (fits : x.invocation+2 < 524288*524288)
    (previous : ∀ j < 14, x.previous j < x.invocation+2) : WorkerCertificate := by
  have valid := holds x call pointer words kind aligned fits previous
  exact WorkerWitnesses.ofExtension .columnParity (assignment x)
    (WorkerExtension.KeccakColumnParity.extension _ (equations _ valid))
    (fun physical placement => WorkerConstraints.KeccakColumnParity.arguments_of_description physical _ placement valid)
    (by rfl)

end Airbender.Compiler.WorkerCompleteness.Parity

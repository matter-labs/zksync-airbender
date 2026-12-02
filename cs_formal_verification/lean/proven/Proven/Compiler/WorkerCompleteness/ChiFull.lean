module
public import Proven.Compiler.WorkerCompleteness.GroupedClock
public import Proven.Compiler.WorkerWitnesses.SplitParameterized

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.ChiFull
open Arithmetic NonVacuous NonVacuous.KeccakSplitSpan Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
local notation "F" => ZMod babyBearModulus

def baseline (x : RowInput) : RowInput := {x with invocation := 1,previous := fun _ => 0}
def previous (x : RowInput) (j : Nat) : Nat := x.previous ([0,2,4,6,8,10].getD j 0)
def assignment (x : RowInput) : Nat → F :=
  GroupedClock.assignment 175 6 x.invocation (previous x) (Chi.assignment (baseline x))

theorem at_0 (x : RowInput) : assignment x 0 = (1 : F) := rfl
theorem at_1 (x : RowInput) : assignment x 1 = ((x.invocation%524288 : Nat) : F) := rfl
theorem at_2 (x : RowInput) : assignment x 2 = ((x.invocation/524288 : Nat) : F) := rfl
theorem at_54 (x : RowInput) : assignment x 54 = (Chi.plane x : F) := rfl
theorem at_175 (x : RowInput) : assignment x 175 = ((x.previous 0%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 0 (by decide) (by decide)).1
theorem at_176 (x : RowInput) : assignment x 176 = ((x.previous 0/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 0 (by decide) (by decide)).2
theorem at_177 (x : RowInput) : assignment x 177 = ((x.previous 2%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 1 (by decide) (by decide)).1
theorem at_178 (x : RowInput) : assignment x 178 = ((x.previous 2/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 1 (by decide) (by decide)).2
theorem at_179 (x : RowInput) : assignment x 179 = ((x.previous 4%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 2 (by decide) (by decide)).1
theorem at_180 (x : RowInput) : assignment x 180 = ((x.previous 4/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 2 (by decide) (by decide)).2
theorem at_181 (x : RowInput) : assignment x 181 = ((x.previous 6%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 3 (by decide) (by decide)).1
theorem at_182 (x : RowInput) : assignment x 182 = ((x.previous 6/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 3 (by decide) (by decide)).2
theorem at_183 (x : RowInput) : assignment x 183 = ((x.previous 8%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 4 (by decide) (by decide)).1
theorem at_184 (x : RowInput) : assignment x 184 = ((x.previous 8/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 4 (by decide) (by decide)).2
theorem at_185 (x : RowInput) : assignment x 185 = ((x.previous 10%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 5 (by decide) (by decide)).1
theorem at_186 (x : RowInput) : assignment x 186 = ((x.previous 10/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 175 6 x.invocation (previous x) _ 5 (by decide) (by decide)).2

theorem asserts (x : RowInput) (clocks : Chi.Clocks x) :
    ∀ i (bound : i < (FlatOperation.constraints (Chi5.importedConstraints (Chi5.setup (p := babyBearModulus)))).length),
      ((FlatOperation.constraints (Chi5.importedConstraints (Chi5.setup (p := babyBearModulus)))).get ⟨i,bound⟩).eval
        (Verification.environment (assignment x)) = 0 := by
  have planeBound : Chi.plane x < 5 := Nat.mod_lt _ (by decide)
  intro i bound
  have small : i < 15 := bound
  interval_cases i <;> op_index
  ·
    refine (GroupedClock.eval_frame 175 6 x.invocation (previous x) (Chi.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    simp only [Expression.eval,Verification.environment,honest_column]
    push_cast
    ring
  ·
    refine (GroupedClock.eval_frame 175 6 x.invocation (previous x) (Chi.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    simp only [Expression.eval,Verification.environment,honest_column,Nat.cast_zero]
  ·
    refine (GroupedClock.eval_frame 175 6 x.invocation (previous x) (Chi.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    simp only [Expression.eval,Verification.environment,honest_column,Nat.cast_zero]
  · have equation := GroupedClock.equation (x.previous 0) x.invocation (4) clocks.registers
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_175,at_176]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 0) x.invocation (4) clocks.registers (by omega) (by omega)
    simp only [Expression.eval,Verification.environment,at_2,at_176]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 2) x.invocation (4*(5+Chi.plane x)) clocks.lane0
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_177,at_178,at_54]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    push_cast at equation
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 2) x.invocation (4*(5+Chi.plane x)) clocks.lane0 (by omega) (by omega)
    simp only [Expression.eval,Verification.environment,at_2,at_178]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 4) x.invocation (4*(4+Chi.plane x)) clocks.lane1
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_179,at_180,at_54]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    push_cast at equation
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 4) x.invocation (4*(4+Chi.plane x)) clocks.lane1 (by omega) (by omega)
    simp only [Expression.eval,Verification.environment,at_2,at_180]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 6) x.invocation (4*(3+Chi.plane x)) clocks.lane2
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_181,at_182,at_54]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    push_cast at equation
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 6) x.invocation (4*(3+Chi.plane x)) clocks.lane2 (by omega) (by omega)
    simp only [Expression.eval,Verification.environment,at_2,at_182]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 8) x.invocation (4*(2+Chi.plane x)) clocks.lane3
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_183,at_184,at_54]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    push_cast at equation
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 8) x.invocation (4*(2+Chi.plane x)) clocks.lane3 (by omega) (by omega)
    simp only [Expression.eval,Verification.environment,at_2,at_184]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 10) x.invocation (4*(1+Chi.plane x)) clocks.lane4
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_185,at_186,at_54]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    push_cast at equation
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 10) x.invocation (4*(1+Chi.plane x)) clocks.lane4 (by omega) (by omega)
    simp only [Expression.eval,Verification.environment,at_2,at_186]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation

theorem timestamps (x : RowInput) (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (aligned : x.invocation%4 = 1) :
    ∀ i (bound : i < (FlatOperation.lookups (Chi5.importedConstraintsTimestampLookups (p := babyBearModulus))).length),
      ((FlatOperation.lookups (Chi5.importedConstraintsTimestampLookups (p := babyBearModulus))).get ⟨i,bound⟩).Contains
        (Verification.environment (assignment x)) := by
  intro i bound
  have small : i < 2 := bound
  interval_cases i <;> op_index
  · have low := Nat.mod_lt x.invocation (by decide : 0 < 524288)
    have residue : x.invocation%524288%4 = 1 := by omega
    refine range_of_eval (n := (x.invocation%524288)/4) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    simp only [Expression.eval,Verification.environment,at_0,at_1]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    have equation : x.invocation%524288 = 1+4*((x.invocation%524288)/4) := by omega
    have cast := congrArg (fun n : Nat => (n : F)) equation
    push_cast at cast
    unfold babyBearModulus at cast ⊢
    linear_combination (norm := ring_nf) (1509949441 : F)*cast
    reduce_mod_char
  · have alignedPointer := pointer.2
    have boundedPointer := pointer.1
    simp only [Word.Bounded,limbBase] at boundedPointer
    refine range_of_eval (n := (x.read 1).lo/256) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    have address : assignment x 12 = ((x.read 1).lo : F) := rfl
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
    (words : ∀ j < portCount x.call, (x.read j).Bounded) (kind : kindAt x.call = .chi5)
    (aligned : x.invocation%4 = 1) (clocks : Chi.Clocks x) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment x))
      (Chi5.clockConstraints Chi5.setup) := by
  have valid : (baseline x).Valid := ⟨call,pointer,words,rfl,by change 3 < 524288; decide⟩
  have queries := Chi.lookups (p := babyBearModulus) (baseline x) valid kind rfl
  have checked : (FlatOperation.lookups (Chi5.importedConstraints (Chi5.setup (p := babyBearModulus)))).all
      (fun q => q.entry.toList.all (GroupedClock.expressionScope 175 6)) = true := by kernel_rfl
  refine Verification.holds_append (holds_of_get (asserts x clocks) ?_) (holds_of_get ?_ (timestamps x pointer aligned))
  · intro i bound
    exact GroupedClock.lookup_frame 175 6 x.invocation (previous x) (Chi.assignment (baseline x)) _
      (List.all_eq_true.mp checked _ (List.get_mem _ _)) (queries i bound)
  · intro i bound
    change i < 0 at bound
    omega

theorem equations (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (Chi5.clockConstraints Chi5.setup)) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (Circuit.equations Captures.KeccakChi5.imported.circuit) := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have same : FlatOperation.constraints (Chi5.clockConstraints (Chi5.setup (p := babyBearModulus))) =
        FlatOperation.constraints (Circuit.equations Captures.KeccakChi5.imported.circuit) := by kernel_rfl
    rw [←same]
    exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).1
  · have empty : FlatOperation.lookups (Circuit.equations (p := babyBearModulus) Captures.KeccakChi5.imported.circuit) = [] := by kernel_rfl
    intro q member
    rw [empty] at member
    cases member

/-- Natural grouped schedules, including a carry across a low-limb boundary,
    construct all native cached equations, source placements and exact lookups. -/
noncomputable def native (x : RowInput)
    (call : x.call < 361) (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (words : ∀ j < portCount x.call, (x.read j).Bounded) (kind : kindAt x.call = .chi5)
    (aligned : x.invocation%4 = 1) (clocks : Chi.Clocks x) : WorkerCertificate := by
  have valid := holds x call pointer words kind aligned clocks
  exact WorkerWitnesses.ofExtension .chi5 (assignment x)
    (WorkerExtension.KeccakChi5.extension _ (equations _ valid))
    (fun physical placement => WorkerConstraints.KeccakChi5.arguments_of_description physical _ placement valid)
    (by rfl)

end Airbender.Compiler.WorkerCompleteness.ChiFull

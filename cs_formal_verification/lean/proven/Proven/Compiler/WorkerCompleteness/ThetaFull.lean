module
public import Proven.Compiler.WorkerCompleteness.GroupedClock
public import Proven.Compiler.WorkerWitnesses.SplitParameterized

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.ThetaFull
open Arithmetic NonVacuous NonVacuous.KeccakSplitSpan Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
local notation "F" => ZMod babyBearModulus

def baseline (x : RowInput) : RowInput := {x with invocation := 1,previous := fun _ => 0}
def previous (x : RowInput) (j : Nat) : Nat := x.previous ([0,2,12,14].getD j 0)
def assignment (x : RowInput) : Nat → F :=
  GroupedClock.assignment 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x))

theorem at_0 (x : RowInput) : assignment x 0 = (1 : F) := rfl
theorem at_1 (x : RowInput) : assignment x 1 = ((x.invocation%524288 : Nat) : F) := rfl
theorem at_2 (x : RowInput) : assignment x 2 = ((x.invocation/524288 : Nat) : F) := rfl
theorem at_84 (x : RowInput) : assignment x 84 = (ThetaRho.flag x 0 : F) := rfl
theorem at_85 (x : RowInput) : assignment x 85 = (ThetaRho.flag x 1 : F) := rfl
theorem at_86 (x : RowInput) : assignment x 86 = (ThetaRho.flag x 2 : F) := rfl
theorem at_87 (x : RowInput) : assignment x 87 = (ThetaRho.flag x 3 : F) := rfl
theorem at_88 (x : RowInput) : assignment x 88 = (ThetaRho.flag x 4 : F) := rfl
theorem at_189 (x : RowInput) : assignment x 189 = ((x.previous 0%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 0 (by decide) (by decide)).1
theorem at_190 (x : RowInput) : assignment x 190 = ((x.previous 0/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 0 (by decide) (by decide)).2
theorem at_191 (x : RowInput) : assignment x 191 = ((x.previous 2%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 1 (by decide) (by decide)).1
theorem at_192 (x : RowInput) : assignment x 192 = ((x.previous 2/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 1 (by decide) (by decide)).2
theorem at_193 (x : RowInput) : assignment x 193 = ((x.previous 12%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 2 (by decide) (by decide)).1
theorem at_194 (x : RowInput) : assignment x 194 = ((x.previous 12/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 2 (by decide) (by decide)).2
theorem at_195 (x : RowInput) : assignment x 195 = ((x.previous 14%524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 3 (by decide) (by decide)).1
theorem at_196 (x : RowInput) : assignment x 196 = ((x.previous 14/524288 : Nat) : F) :=
  (GroupedClock.previous_fields 189 4 x.invocation (previous x) _ 3 (by decide) (by decide)).2

def beforeDistance (x : RowInput) : Nat := 4*(ThetaRho.flag x 0+6*ThetaRho.flag x 1+2*ThetaRho.flag x 2+2*ThetaRho.flag x 3+2*ThetaRho.flag x 4)
def afterDistance (x : RowInput) : Nat := 4*(4*ThetaRho.flag x 0+4*ThetaRho.flag x 1+4*ThetaRho.flag x 2+3*ThetaRho.flag x 3+3*ThetaRho.flag x 4)

theorem distances (x : RowInput) : 2 < beforeDistance x ∧ beforeDistance x < 524288 ∧
    2 < afterDistance x ∧ afterDistance x < 524288 := by
  have bound := Nat.mod_lt x.call (by decide : 0 < 5)
  generalize h : x.call%5 = k at bound
  unfold beforeDistance afterDistance ThetaRho.flag
  rw [h]
  interval_cases k <;> decide

theorem asserts (x : RowInput) (valid : (baseline x).Valid) (kind : kindAt x.call = .thetaRho)
    (clocks : ThetaRho.Clocks x) :
    ∀ i (bound : i < (FlatOperation.constraints (ThetaRho.importedConstraints (ThetaRho.setup (p := babyBearModulus)))).length),
      ((FlatOperation.constraints (ThetaRho.importedConstraints (ThetaRho.setup (p := babyBearModulus)))).get ⟨i,bound⟩).eval
        (Verification.environment (assignment x)) = 0 := by
  have top (m : Nat) : ThetaRho.top (baseline x) m ≤ 1 := by
    have h := valid.limb (l := 6) (by change 6 < Call.slotCount (kindAt x.call); rw [kind]; decide) m
    unfold ThetaRho.top
    omega
  intro i bound
  have small : i < 35 := bound
  interval_cases i <;> op_index
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    simp only [Expression.eval,Verification.environment,honest_column]
    push_cast
    ring
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    simp only [Expression.eval,Verification.environment,honest_column,Nat.cast_zero]
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    simp only [Expression.eval,Verification.environment,honest_column,Nat.cast_zero]
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_3 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_4 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_5 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_6 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_7 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_8 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_9 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_10 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_11 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_12 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_13 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_14 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_15 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_16 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_17 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_18 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_19 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_20 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_21 (baseline x) ThetaRho.setup
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact ThetaRho.rotation_22 (baseline x) ThetaRho.setup
  · have equation := GroupedClock.equation (x.previous 0) x.invocation (4) clocks.registers
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_189,at_190]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 0) x.invocation (4) clocks.registers (by decide) (by decide)
    simp only [Expression.eval,Verification.environment,at_2,at_190]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 2) x.invocation (20) clocks.lanes
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_191,at_192]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 2) x.invocation (20) clocks.lanes (by decide) (by decide)
    simp only [Expression.eval,Verification.environment,at_2,at_192]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 12) x.invocation (beforeDistance x) clocks.before
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_193,at_194,at_84,at_85,at_86,at_87,at_88]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    dsimp only [beforeDistance,afterDistance] at equation
    push_cast at equation
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 12) x.invocation (beforeDistance x) clocks.before (distances x).1 (distances x).2.1
    simp only [Expression.eval,Verification.environment,at_2,at_194]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  · have equation := GroupedClock.equation (x.previous 14) x.invocation (afterDistance x) clocks.after
    simp only [Expression.eval,Verification.environment,at_0,at_1,at_2,at_195,at_196,at_84,at_85,at_86,at_87,at_88]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    dsimp only [beforeDistance,afterDistance] at equation
    push_cast at equation
    linear_combination equation
  · have equation := GroupedClock.borrow_boolean (x.previous 14) x.invocation (afterDistance x) clocks.after (distances x).2.2.1 (distances x).2.2.2
    simp only [Expression.eval,Verification.environment,at_2,at_196]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]
    linear_combination equation
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact flag_eval (ThetaRho.assignment_68 (baseline x)) (top 0)
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact flag_eval (ThetaRho.assignment_69 (baseline x)) (top 1)
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact flag_eval (ThetaRho.assignment_70 (baseline x)) (top 2)
  ·
    refine (GroupedClock.eval_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _ (by kernel_rfl)).trans ?_
    exact flag_eval (ThetaRho.assignment_71 (baseline x)) (top 3)


theorem timestamps (x : RowInput) (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (aligned : x.invocation%4 = 1) :
    ∀ i (bound : i < (FlatOperation.lookups (ThetaRho.importedConstraintsTimestampLookups (p := babyBearModulus))).length),
      ((FlatOperation.lookups (ThetaRho.importedConstraintsTimestampLookups (p := babyBearModulus))).get ⟨i,bound⟩).Contains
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
    have address : assignment x 14 = ((x.read 1).lo : F) := rfl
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
    (words : ∀ j < portCount x.call, (x.read j).Bounded) (kind : kindAt x.call = .thetaRho)
    (aligned : x.invocation%4 = 1) (clocks : ThetaRho.Clocks x) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment x))
      (ThetaRho.clockConstraints ThetaRho.setup) := by
  have valid : (baseline x).Valid := ⟨call,pointer,words,rfl,by change 3 < 524288; decide⟩
  have queries := ThetaRho.lookups (p := babyBearModulus) (baseline x) valid kind rfl
  have checked : (FlatOperation.lookups (ThetaRho.importedConstraints (ThetaRho.setup (p := babyBearModulus)))).all
      (fun q => q.entry.toList.all (GroupedClock.expressionScope 189 4)) = true := by kernel_rfl
  refine Verification.holds_append (holds_of_get (asserts x valid kind clocks) ?_) (holds_of_get ?_ (timestamps x pointer aligned))
  · intro i bound
    exact GroupedClock.lookup_frame 189 4 x.invocation (previous x) (ThetaRho.assignment (baseline x)) _
      (List.all_eq_true.mp checked _ (List.get_mem _ _)) (queries i bound)
  · intro i bound
    change i < 0 at bound
    omega

theorem equations (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (ThetaRho.clockConstraints ThetaRho.setup)) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (Circuit.equations Captures.KeccakThetaRho.imported.circuit) := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  constructor
  · have same : FlatOperation.constraints (ThetaRho.clockConstraints (ThetaRho.setup (p := babyBearModulus))) =
        FlatOperation.constraints (Circuit.equations Captures.KeccakThetaRho.imported.circuit) := by kernel_rfl
    rw [←same]
    exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).1
  · have empty : FlatOperation.lookups (Circuit.equations (p := babyBearModulus) Captures.KeccakThetaRho.imported.circuit) = [] := by kernel_rfl
    intro q member
    rw [empty] at member
    cases member

/-- Natural grouped schedules, including a carry across a low-limb boundary,
    construct all native cached equations, source placements and exact lookups. -/
noncomputable def native (x : RowInput)
    (call : x.call < 361) (pointer : (x.read 1).Bounded ∧ (x.read 1).lo%256 = 0)
    (words : ∀ j < portCount x.call, (x.read j).Bounded) (kind : kindAt x.call = .thetaRho)
    (aligned : x.invocation%4 = 1) (clocks : ThetaRho.Clocks x) : WorkerCertificate := by
  have valid := holds x call pointer words kind aligned clocks
  exact WorkerWitnesses.ofExtension .thetaRho (assignment x)
    (WorkerExtension.KeccakThetaRho.extension _ (equations _ valid))
    (fun physical placement => WorkerConstraints.KeccakThetaRho.arguments_of_description physical _ placement valid)
    (by rfl)

end Airbender.Compiler.WorkerCompleteness.ThetaFull

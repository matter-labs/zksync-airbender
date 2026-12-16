module
public import Proven.Bigint.Construction.Frame
public import Human.Circuits.Bigint.Tables.Setup
public import Proven.Bigint.OpIndex

@[expose] public section
namespace Airbender.Bigint.Construction
open Trace.Construction
set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

private theorem quotient32 (n : Nat) (aligned : n % 32 = 0) :
    (-62914560 : F) * (n : F) = ((n / 32 : Nat) : F) := by
  have natural : n = 32 * (n / 32) := by omega
  have identity := congrArg (fun k : Nat => (k : F)) natural
  push_cast at identity
  have inverse : (-62914560 : F) * 32 = 1 := by decide +kernel
  rw [identity, ← mul_assoc, inverse, one_mul]

private theorem quotient4 (n : Nat) (aligned : n % 4 = 1) :
    (-503316480 : F) * ((n : F) - 1) = ((n / 4 : Nat) : F) := by
  have natural : n = 1 + 4 * (n / 4) := by omega
  have identity := congrArg (fun k : Nat => (k : F)) natural
  push_cast at identity
  have inverse : (-503316480 : F) * 4 = 1 := by decide +kernel
  calc
    (-503316480 : F) * ((n : F) - 1) = -503316480 * (4 * ((n / 4 : Nat) : F)) := by rw [identity]; ring
    _ = ((n / 4 : Nat) : F) := by rw [← mul_assoc, inverse, one_mul]

/-- The two core pointer queries use exact aligned quotients of their low limbs. -/
theorem pointer_clocks (args : Arguments) (valid : Valid args) (i : Fin 2) :
    ((FlatOperation.lookups (importedConstraints (setupTable (p := babyBearModulus)))).get
      ⟨32+i.val, by rw [lookup_count]; omega⟩).Contains (Verification.environment (assignment args)) := by
  have destination : args.destination.toNat % 65536 % 32 = 0 := by
    have parts := Nat.mod_add_div args.destination.toNat 65536
    have aligned := valid.destination
    omega
  have sourcePointer : args.sourcePointer.toNat % 65536 % 32 = 0 := by
    have parts := Nat.mod_add_div args.sourcePointer.toNat 65536
    have aligned := valid.sourcePointer
    omega
  have destBound := Nat.mod_lt args.destination.toNat (by decide : 0 < 65536)
  have sourceBound := Nat.mod_lt args.sourcePointer.toNat (by decide : 0 < 65536)
  fin_cases i <;> op_index
  · apply NonVacuous.range_of_eval (n := args.destination.toNat % 65536 / 32) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    simp only [Expression.eval, Verification.environment, (destination_values args).1]
    push_cast
    linear_combination quotient32 _ destination
  · apply NonVacuous.range_of_eval (n := args.sourcePointer.toNat % 65536 / 32) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    simp only [Expression.eval, Verification.environment, (source_pointer_values args).1]
    push_cast
    linear_combination quotient32 _ sourcePointer

private theorem timestamp_port_shape (i : Fin 19) :
    (FlatOperation.lookups (importedConstraintsTimestampLookups (p := babyBearModulus))).get
      ⟨1+2*i.val, by rw [timestamp_count]; omega⟩ =
        Trace.timestampLookup (Delegation.Proofs.clockLower (216+3*i.val) (218+3*i.val)) ∧
    (FlatOperation.lookups (importedConstraintsTimestampLookups (p := babyBearModulus))).get
      ⟨2+2*i.val, by rw [timestamp_count]; omega⟩ =
        Trace.timestampLookup (Delegation.Proofs.clockUpper (217+3*i.val) (218+3*i.val)) := by
  constructor <;> fin_cases i <;> op_index <;> rfl

private theorem timestamp_pointer_shape (i : Fin 2) :
    (FlatOperation.lookups (importedConstraintsTimestampLookups (p := babyBearModulus))).get
      ⟨39+i.val, by rw [timestamp_count]; omega⟩ =
    (FlatOperation.lookups (importedConstraints (setupTable (p := babyBearModulus)))).get
      ⟨32+i.val, by rw [lookup_count]; omega⟩ := by
  fin_cases i <;> op_index

private theorem invocation_clock (args : Arguments) (valid : Valid args) :
    ((FlatOperation.lookups (importedConstraintsTimestampLookups (p := babyBearModulus))).get
      ⟨0, by rw [timestamp_count]; decide⟩).Contains (Verification.environment (assignment args)) := by
  have low := Nat.mod_lt args.time (by decide : 0 < 524288)
  have aligned : args.time % 524288 % 4 = 1 := by have := valid.invocation; omega
  op_index
  apply NonVacuous.range_of_eval (n := args.time % 524288 / 4) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
  simp only [Expression.eval, Verification.environment, (invocation_values args).1, execute_value]
  push_cast
  linear_combination quotient4 _ aligned

/-- All forty-one native timestamp/alignment queries are constructed over the
    full two-limb clock domain. -/
theorem timestamp_lookups (args : Arguments) (valid : Valid args) :
    ∀ query ∈ FlatOperation.lookups (importedConstraintsTimestampLookups (p := babyBearModulus)),
      query.Contains (Verification.environment (assignment args)) := by
  intro query member
  obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
  have count : i < 41 := by simpa only [timestamp_count] using bound
  by_cases zero : i = 0
  · subst i
    exact invocation_clock args valid
  by_cases pointer : 39 ≤ i
  · have index : 39+(i-39) = i := by omega
    have result := pointer_clocks args valid ⟨i-39, by omega⟩
    rw [← timestamp_pointer_shape ⟨i-39, by omega⟩] at result
    simpa only [index] using result
  have lower : i - 1 < 38 := by omega
  have port : (i-1)/2 < 19 := by omega
  have remainder := Nat.mod_add_div (i-1) 2
  have small := Nat.mod_lt (i-1) (by decide : 0 < 2)
  by_cases even : (i-1)%2 = 0
  · have index : 1+2*((i-1)/2) = i := by omega
    have result := (port_clocks args valid ⟨(i-1)/2,port⟩).1
    rw [← (timestamp_port_shape ⟨(i-1)/2,port⟩).1] at result
    simpa only [index] using result
  · have index : 2+2*((i-1)/2) = i := by omega
    have result := (port_clocks args valid ⟨(i-1)/2,port⟩).2
    rw [← (timestamp_port_shape ⟨(i-1)/2,port⟩).2] at result
    simpa only [index] using result

end Airbender.Bigint.Construction

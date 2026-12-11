module
public import Proven.Bigint.Construction.Values
public import Proven.NonVacuous.ClockCompleteness

@[expose] public section
namespace Airbender.Bigint.Construction
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

/-- Architectural alignment and native clock capacity. The local row constructor
    assumes no arithmetic, lookup, memory-history or permutation certificate. -/
structure Valid (args : Arguments) : Prop where
  destination : args.destination.toNat % 32 = 0
  sourcePointer : args.sourcePointer.toNat % 32 = 0
  invocation : args.time % 4 = 1
  capacity : args.time + 2 < 524288 * 524288
  previous : ∀ i, args.previous i < args.time + 2

theorem worker_no_carry (time : Nat) (aligned : time % 4 = 1) :
    (time + 2) % 524288 = time % 524288 + 2 ∧ (time + 2) / 524288 = time / 524288 := by
  have quotient := Nat.mod_add_div time 524288
  have low := Nat.mod_lt time (by decide : 0 < 524288)
  have alignedLow : time % 524288 % 4 = 1 := by omega
  have next := Nat.mod_add_div (time + 2) 524288
  have nextLow := Nat.mod_lt (time + 2) (by decide : 0 < 524288)
  omega

/-- Both comparison limbs are constructed from actual predecessor clocks,
    including differing high limbs and either borrow value. -/
theorem clock_values (args : Arguments) (valid : Valid args) (i : Fin 19) :
    assignment args (216 + 3*i.val) - assignment args 1 - 2 + 524288 * assignment args (218 + 3*i.val) =
      (Clock.lowDifference (args.previous i) (args.time + 2) : F) ∧
    assignment args (217 + 3*i.val) - assignment args 2 + 524288 - assignment args (218 + 3*i.val) =
      (Clock.highDifference (args.previous i) (args.time + 2) : F) := by
  rw [(invocation_values args).1, (invocation_values args).2,
    (previous_values args i).1, (previous_values args i).2.1, (previous_values args i).2.2]
  have equations := Clock.comparison_equations (p := babyBearModulus) (args.previous i) (args.time + 2)
    (valid.previous i) valid.capacity
  have noCarry := worker_no_carry args.time valid.invocation
  rw [noCarry.1, noCarry.2] at equations
  push_cast at equations
  constructor
  · linear_combination equations.1
  · exact equations.2

/-- The native lower/upper comparison queries are supplied by constructed
    bounded differences, over the full two-limb timestamp capacity. -/
theorem port_clocks (args : Arguments) (valid : Valid args) (i : Fin 19) :
    (Trace.timestampLookup (Delegation.Proofs.clockLower (216+3*i.val) (218+3*i.val))).Contains
      (Verification.environment (assignment args)) ∧
    (Trace.timestampLookup (Delegation.Proofs.clockUpper (217+3*i.val) (218+3*i.val))).Contains
      (Verification.environment (assignment args)) := by
  have values := clock_values args valid i
  have bounds := Clock.comparison_bounds (args.previous i) (args.time + 2) (valid.previous i) valid.capacity
  constructor
  · apply NonVacuous.range_of_eval (n := Clock.lowDifference (args.previous i) (args.time + 2)) ?_ bounds.1 (by decide)
    dsimp only [Delegation.Proofs.clockLower, Templates.sumFrom, List.foldl, Expression.eval, Verification.environment]
    push_cast
    linear_combination values.1
  · apply NonVacuous.range_of_eval (n := Clock.highDifference (args.previous i) (args.time + 2)) ?_ bounds.2 (by decide)
    dsimp only [Delegation.Proofs.clockUpper, Templates.sumFrom, List.foldl, Expression.eval, Verification.environment]
    push_cast
    linear_combination values.2

end Airbender.Bigint.Construction

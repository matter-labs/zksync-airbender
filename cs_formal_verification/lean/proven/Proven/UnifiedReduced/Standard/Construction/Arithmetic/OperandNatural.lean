module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem operand_equations (mode : Mode) (pc : Nat) (args : Arguments) (pcFits : pc < 4294967296) :
    (if mode = .sub then
      result mode pc args % 65536 + rightValue mode args % 65536 =
        leftValue mode pc args % 65536 + 65536 * carryLow mode pc args
    else leftValue mode pc args % 65536 + rightValue mode args % 65536 + extraValue mode args % 65536 =
      result mode pc args % 65536 + 65536 * (carryLow mode pc args + extraLow mode pc args)) ∧
    (if mode = .sub then
      result mode pc args / 65536 + rightValue mode args / 65536 + carryLow mode pc args =
        leftValue mode pc args / 65536 + 65536 * carryHigh mode pc args
    else leftValue mode pc args / 65536 + rightValue mode args / 65536 + extraValue mode args / 65536 +
        carryLow mode pc args + extraLow mode pc args =
      result mode pc args / 65536 + 65536 * (carryHigh mode pc args + extraHigh mode pc args)) := by
  cases mode
  all_goals simp only [result, carryLow, carryHigh, extraLow, extraHigh, leftValue,
    rightValue, extraValue, readFirst, readSecond, Mode.readsFirst, Mode.usesImmediate,
    reduceCtorEq, ↓reduceIte]
  · simpa only [Nat.zero_mod, Nat.zero_div, Nat.add_zero] using
      double_limbs args.first.toNat args.second.toNat args.first.isLt args.second.isLt
  · exact sub_limbs args.first.toNat args.second.toNat args.first.isLt args.second.isLt
  · exact triple_limbs args.first.toNat args.second.toNat args.old.toNat
      args.first.isLt args.second.isLt args.old.isLt
  · simpa only [Nat.zero_mod, Nat.zero_div, Nat.add_zero] using
      double_limbs args.first.toNat args.immediate.toNat args.first.isLt args.immediate.isLt
  · simpa only [Nat.zero_mod, Nat.zero_div, Nat.add_zero] using
      double_limbs 0 args.immediate.toNat (by decide) args.immediate.isLt
  · simpa only [Nat.zero_mod, Nat.zero_div, Nat.add_zero] using
      double_limbs pc args.immediate.toNat pcFits args.immediate.isLt


end Airbender.UnifiedReduced.Standard.Construction.Arithmetic

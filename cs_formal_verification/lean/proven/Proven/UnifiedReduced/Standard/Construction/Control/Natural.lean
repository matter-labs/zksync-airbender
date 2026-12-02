module
public import Proven.UnifiedReduced.Standard.Construction.Control.Data

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
set_option warningAsError true

theorem first_bound (mode : Mode) (args : Arguments) : readFirst mode args < 4294967296 := by
  unfold readFirst
  split
  · decide
  · exact args.first.isLt

theorem second_bound (mode : Mode) (args : Arguments) : readSecond mode args < 4294967296 := by
  unfold readSecond
  split
  · exact args.second.isLt
  · decide

theorem difference_bound (mode : Mode) (s : Parameters) (args : Arguments) :
    difference mode s args < 4294967296 := by
  unfold difference
  split <;> exact Nat.mod_lt _ (by decide)

theorem zero_bit (mode : Mode) (s : Parameters) (args : Arguments) :
    zeroBit mode s args = 0 ∨ zeroBit mode s args = 1 := by
  unfold zeroBit
  split <;> simp

theorem high_borrow_bit (mode : Mode) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) : highBorrow mode s args = 0 ∨ highBorrow mode s args = 1 := by
  unfold highBorrow Arithmetic.borrowHigh
  split_ifs <;> omega

theorem key_bound (mode : Mode) (s : Parameters) (args : Arguments) (pcFits : s.pc + 4 < 4294967296) :
    key mode s args < 128 := by
  have a := first_bound mode args
  have b := second_bound mode args
  have c := high_borrow_bit mode s args pcFits
  have d := zero_bit mode s args
  have tag : mode.tag < 8 := by cases mode <;> decide
  unfold key
  omega

theorem resolved_bit (mode : Mode) (s : Parameters) (args : Arguments) :
    resolved mode s args = 0 ∨ resolved mode s args = 1 := by
  have flag (b : Bool) : (if b then (1 : Nat) else 0) = 0 ∨ (if b then (1 : Nat) else 0) = 1 := by
    cases b <;> simp
  exact flag _

theorem increment_bound (mode : Mode) (s : Parameters) (args : Arguments) :
    increment mode s args < 4294967296 := by
  unfold increment
  split_ifs
  · exact args.immediate.isLt
  · decide
  · exact args.immediate.isLt

theorem base_bound (mode : Mode) (s : Parameters) (args : Arguments) (pcFits : s.pc + 4 < 4294967296) :
    base mode s args < 4294967296 := by
  unfold base
  split
  · exact first_bound mode args
  · omega

theorem target_bound (mode : Mode) (s : Parameters) (args : Arguments) : target mode s args < 4294967296 :=
  Nat.mod_lt _ (by decide)

theorem addition_limbs (a b : Nat) :
    a % 65536 + b % 65536 = (a + b) % 4294967296 % 65536 +
      65536 * ((a % 65536 + b % 65536) / 65536) ∧
    a / 65536 + b / 65536 + (a % 65536 + b % 65536) / 65536 =
      (a + b) % 4294967296 / 65536 + 65536 * ((a + b) / 4294967296) := by
  simpa only [Arithmetic.output, Arithmetic.lowCount, Arithmetic.highCount, Nat.zero_mod,
    Nat.zero_div, Nat.add_zero] using Arithmetic.sum_limbs a b 0

theorem addition_bits (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    ((a % 65536 + b % 65536) / 65536 = 0 ∨ (a % 65536 + b % 65536) / 65536 = 1) ∧
    ((a + b) / 4294967296 = 0 ∨ (a + b) / 4294967296 = 1) := by
  have h := Arithmetic.double_counts a b ha hb
  simp only [Arithmetic.lowCount, Arithmetic.highCount, Nat.zero_mod, Nat.add_zero] at h
  omega

end Airbender.UnifiedReduced.Standard.Construction.Control

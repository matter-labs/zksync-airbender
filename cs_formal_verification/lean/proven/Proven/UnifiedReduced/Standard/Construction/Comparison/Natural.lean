module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Data

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
set_option warningAsError true

theorem right_limbs (mode : Mode) (args : Arguments) :
    (readSecond mode args).toNat % 65536 + (readImmediate mode args).toNat % 65536 =
      (right mode args).toNat % 65536 ∧
    (readSecond mode args).toNat / 65536 + (readImmediate mode args).toNat / 65536 =
      (right mode args).toNat / 65536 := by
  cases mode <;> simp [readSecond, readImmediate, right, Mode.immediate]

theorem borrow_low_bit (mode : Mode) (args : Arguments) :
    Arithmetic.borrowLow args.first.toNat (right mode args).toNat = 0 ∨
      Arithmetic.borrowLow args.first.toNat (right mode args).toNat = 1 := by
  unfold Arithmetic.borrowLow
  split <;> simp

theorem borrow_high_bit (mode : Mode) (args : Arguments) :
    Arithmetic.borrowHigh args.first.toNat (right mode args).toNat = 0 ∨
      Arithmetic.borrowHigh args.first.toNat (right mode args).toNat = 1 := by
  unfold Arithmetic.borrowHigh
  split <;> simp

theorem zero_bit (mode : Mode) (args : Arguments) : zeroBit mode args = 0 ∨ zeroBit mode args = 1 := by
  unfold zeroBit
  split <;> simp

theorem sign_first_bound (args : Arguments) : signFirst args < 2 := by
  have bound := args.first.isLt
  unfold signFirst
  omega

theorem sign_right_bound (mode : Mode) (args : Arguments) : signRight mode args < 2 := by
  have bound := (right mode args).isLt
  unfold signRight
  omega

theorem key_bound (mode : Mode) (args : Arguments) : key mode args < 128 := by
  have a := sign_first_bound args
  have b := sign_right_bound mode args
  have c := borrow_high_bit mode args
  have d := zero_bit mode args
  unfold key
  cases mode <;> simp only [Mode.tag] <;> omega

theorem result_bit (mode : Mode) (args : Arguments) : result mode args = 0 ∨ result mode args = 1 := by
  have flag (b : Bool) : (if b then (1 : Nat) else 0) = 0 ∨ (if b then (1 : Nat) else 0) = 1 := by
    cases b <;> simp
  exact flag _

theorem difference_bound (mode : Mode) (args : Arguments) : difference mode args < 4294967296 :=
  Nat.mod_lt _ (by decide)

theorem output_limbs (mode : Mode) (args : Arguments) :
    (output mode args).toNat % 65536 = result mode args ∧ (output mode args).toNat / 65536 = 0 := by
  have small := result_bit mode args
  rcases small with h | h <;> simp [output, h]

def cleanPC (pc : Nat) : Nat := pc + 4 - (pc + 4) % 4

theorem clean_pc_limbs (s : Modular.FrameConstruction.Parameters) :
    cleanPC s.pc % 65536 = cleanLow s ∧ cleanPC s.pc / 65536 = (s.pc + 4) / 65536 := by
  unfold cleanPC cleanLow
  omega

theorem clean_pc_bound (pc : Nat) (bound : pc + 4 < 4294967296) : cleanPC pc < 4294967296 :=
  lt_of_le_of_lt (Nat.sub_le _ _) bound

end Airbender.UnifiedReduced.Standard.Construction.Comparison

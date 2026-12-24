module
public import Proven.UnifiedReduced.Standard.Construction.Shift.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Shift
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem valid_tag (mode : Mode) : mode.tag = 1 ∨ mode.tag = 2 ∨ mode.tag = 3 ∨ mode.tag = 5 := by
  cases mode <;> decide

theorem amount_bound (mode : Mode) (args : Arguments) : amount mode args < 32 := by
  cases mode
  all_goals first
    | exact Nat.mod_lt _ (by decide)
    | simp [amount, helper, immediate, readSecond, Mode.readsSecond, Mode.immediate, Binary.byte]

theorem reverse_amount (mode : Mode) (args : Arguments) : mode.tag = 5 → amount mode args = 0 := by
  cases mode <;> simp [Mode.tag, amount, helper, immediate, readSecond, Mode.readsSecond, Mode.immediate, Binary.byte]

theorem low_parts (mode : Mode) (args : Arguments) :
    (output mode args).toNat % 65536 =
      part mode args 0 0 + 256 * part mode args 0 1 +
      (part mode args 1 0 + 256 * part mode args 1 1) +
      (part mode args 2 0 + 256 * part mode args 2 1) +
      (part mode args 3 0 + 256 * part mode args 3 1) := by
  have halves := Verification.shift_contribution_halves mode.tag (valid_tag mode) args.first
    (amount mode args) (reverse_amount mode args) (0 : Fin 2)
  have pair (i : Fin 4) : ((contribution mode args i).extractLsb' 0 16).toNat =
      part mode args i 0 + 256 * part mode args i 1 := by
    rw [(Rotate.word_limbs _).1]
    exact (Binary.byte_pairs (contribution mode args i)).1
  change ((output mode args).extractLsb' 0 16).toNat =
    ((contribution mode args 0).extractLsb' 0 16).toNat +
    ((contribution mode args 1).extractLsb' 0 16).toNat +
    ((contribution mode args 2).extractLsb' 0 16).toNat +
    ((contribution mode args 3).extractLsb' 0 16).toNat at halves
  rw [(Rotate.word_limbs _).1, pair 0, pair 1, pair 2, pair 3] at halves
  exact halves

theorem high_parts (mode : Mode) (args : Arguments) :
    (output mode args).toNat / 65536 =
      part mode args 0 2 + 256 * part mode args 0 3 +
      (part mode args 1 2 + 256 * part mode args 1 3) +
      (part mode args 2 2 + 256 * part mode args 2 3) +
      (part mode args 3 2 + 256 * part mode args 3 3) := by
  have halves := Verification.shift_contribution_halves mode.tag (valid_tag mode) args.first
    (amount mode args) (reverse_amount mode args) (1 : Fin 2)
  have pair (i : Fin 4) : ((contribution mode args i).extractLsb' 16 16).toNat =
      part mode args i 2 + 256 * part mode args i 3 := by
    rw [(Rotate.word_limbs _).2]
    exact (Binary.byte_pairs (contribution mode args i)).2
  change ((output mode args).extractLsb' 16 16).toNat =
    ((contribution mode args 0).extractLsb' 16 16).toNat +
    ((contribution mode args 1).extractLsb' 16 16).toNat +
    ((contribution mode args 2).extractLsb' 16 16).toNat +
    ((contribution mode args 3).extractLsb' 16 16).toNat at halves
  rw [(Rotate.word_limbs _).2, pair 0, pair 1, pair 2, pair 3] at halves
  exact halves

end Airbender.UnifiedReduced.Standard.Construction.Shift

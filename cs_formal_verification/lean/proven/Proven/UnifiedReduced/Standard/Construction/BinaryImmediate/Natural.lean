module
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem sign_bound (args : Arguments) : sign args < 256 := by
  unfold sign
  split <;> decide

theorem immediate_byte_bound (args : Arguments) (i : Fin 4) : immediateByte args i < 256 := by
  unfold immediateByte
  split_ifs
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact sign_bound args

/-- The helper word repeats the sign-extension byte in both upper positions. -/
theorem padded_bytes (args : Arguments) (i : Fin 4) :
    (Binary.byte (padded args) i).toNat = immediateByte args i := by
  have b0 := immediate_byte_bound args 0
  have b1 := immediate_byte_bound args 1
  have bs := sign_bound args
  have fits : immediateByte args 0 + 256 * immediateByte args 1 +
      65536 * sign args + 16777216 * sign args < 4294967296 := by omega
  fin_cases i
  all_goals simp only [Binary.byte, BitVec.extractLsb', padded, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt fits]
  · change (immediateByte args 0 + 256 * immediateByte args 1 + 65536 * sign args +
      16777216 * sign args) / 1 % 256 = immediateByte args 0
    omega
  · change (immediateByte args 0 + 256 * immediateByte args 1 + 65536 * sign args +
      16777216 * sign args) / 256 % 256 = immediateByte args 1
    omega
  · change (immediateByte args 0 + 256 * immediateByte args 1 + 65536 * sign args +
      16777216 * sign args) / 65536 % 256 = sign args
    omega
  · change (immediateByte args 0 + 256 * immediateByte args 1 + 65536 * sign args +
      16777216 * sign args) / 16777216 % 256 = sign args
    have rest : immediateByte args 0 + 256 * immediateByte args 1 + 65536 * sign args < 16777216 := by omega
    rw [Nat.add_mul_div_left, Nat.div_eq_of_lt rest]
    · simpa using Nat.mod_eq_of_lt bs
    · decide

end Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate

module
public import Proven.UnifiedReduced.Standard.Construction.Binary.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem byte_pairs (value : BitVec 32) :
    value.toNat % 65536 = (byte value 0).toNat + 256 * (byte value 1).toNat ∧
    value.toNat / 65536 = (byte value 2).toNat + 256 * (byte value 3).toNat := by
  have bound := value.isLt
  simp only [byte, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_ofNat, Nat.reduceMul, Nat.reducePow, Nat.div_one]
  change value.toNat % 65536 = value.toNat % 256 + 256 * (value.toNat / 256 % 256) ∧
    value.toNat / 65536 = value.toNat / 65536 % 256 + 256 * (value.toNat / 16777216 % 256)
  omega

theorem output_bounds (mode : Mode) (args : Arguments) : low mode args < 65536 ∧ high mode args < 65536 := by
  have b0 : resultByte mode args 0 < 256 := (mode.operation _ _).isLt
  have b1 : resultByte mode args 1 < 256 := (mode.operation _ _).isLt
  have b2 : resultByte mode args 2 < 256 := (mode.operation _ _).isLt
  have b3 : resultByte mode args 3 < 256 := (mode.operation _ _).isLt
  dsimp only [low, high]
  omega

theorem output_limbs (mode : Mode) (args : Arguments) :
    (output mode args).toNat % 65536 = low mode args ∧
    (output mode args).toNat / 65536 = high mode args := by
  have bounds := output_bounds mode args
  have fits : low mode args + 65536 * high mode args < 4294967296 := by omega
  simp only [output, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  omega

end Airbender.UnifiedReduced.Standard.Construction.Binary

module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem word_limbs (value : BitVec 32) :
    (value.extractLsb' 0 16).toNat = value.toNat % 65536 ∧
    (value.extractLsb' 16 16).toNat = value.toNat / 65536 := by
  have high : value.toNat / 65536 < 65536 := by have bound := value.isLt; omega
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.div_one]
  exact ⟨trivial, Nat.mod_eq_of_lt high⟩

theorem low_parts (kind : Fin 4) (args : Arguments) :
    ((output kind args).extractLsb' 0 16).toNat =
      part kind args 0 0 + 256 * part kind args 0 1 +
      (part kind args 1 3 + 256 * part kind args 1 0) +
      (part kind args 2 2 + 256 * part kind args 2 3) +
      (part kind args 3 1 + 256 * part kind args 3 2) := by
  have result := Airbender.Arithmetic.rotated_limb_bytes (args.first ^^^ args.second) kind (0 : Fin 2)
  rw [Airbender.Arithmetic.sum_four] at result
  exact result

theorem high_parts (kind : Fin 4) (args : Arguments) :
    ((output kind args).extractLsb' 16 16).toNat =
      part kind args 0 2 + 256 * part kind args 0 3 +
      (part kind args 1 1 + 256 * part kind args 1 2) +
      (part kind args 2 0 + 256 * part kind args 2 1) +
      (part kind args 3 3 + 256 * part kind args 3 0) := by
  have result := Airbender.Arithmetic.rotated_limb_bytes (args.first ^^^ args.second) kind (1 : Fin 2)
  rw [Airbender.Arithmetic.sum_four] at result
  exact result

/-- The fixed table's rotated byte is the corresponding chunk of the XOR word. -/
theorem contribution (kind : Fin 4) (args : Arguments) (i : Fin 4) :
    Airbender.Arithmetic.rotatedByte32 (args.first ^^^ args.second) kind i =
      (BitVec.ofNat 32 ((Binary.byte args.first i).toNat ^^^ (Binary.byte args.second i).toNat)).rotateRight (amount kind) := by
  unfold Airbender.Arithmetic.rotatedByte32
  rw [BitVec.extractLsb'_xor]
  apply congrArg (fun x : BitVec 32 => x.rotateRight (amount kind))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ofNat]
  rfl

end Airbender.UnifiedReduced.Standard.Construction.Rotate

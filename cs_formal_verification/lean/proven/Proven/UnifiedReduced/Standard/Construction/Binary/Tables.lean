module
public import Proven.UnifiedReduced.Standard.Construction.Binary.Fields

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def Mode.offset : Mode → Nat | .xor => 257 | .or => 65793 | .and => 131329

def Mode.tableTag : Mode → Nat | .xor => 4 | .or => 6 | .and => 7

def row (mode : Mode) (a b : BitVec 8) : Vector Nat 10 :=
  #v[a.toNat, b.toNat, (mode.operation a b).toNat, 0, 0, 0, 0, 0, 0, mode.tag]

/-- The constructed byte-operation tuple is an actual fixed setup row. -/
theorem fixed_row (mode : Mode) (a b : BitVec 8) :
    ∃ i : Fin 1048961, row mode a b = Setup.fixedRow i := by
  let key : Fin 65536 := ⟨a.toNat * 256 + b.toNat, by have ha := a.isLt; have hb := b.isLt; omega⟩
  have bound : mode.offset + key.val < 524545 := by
    have small := key.isLt
    cases mode <;> dsimp [Mode.offset] <;> omega
  refine ⟨⟨mode.offset + key.val, lt_trans bound (by decide)⟩, ?_⟩
  have split : ByteUtils.splitTwoBytes key = (a.toFin, b.toFin) := by
    apply Prod.ext <;> apply Fin.ext
    all_goals dsimp [ByteUtils.splitTwoBytes, key]
    all_goals have ha := a.isLt; have hb := b.isLt; omega
  have keyBound := key.isLt
  have selected : Verification.shiftBinopRow ⟨mode.offset + key.val, bound⟩ =
      Verification.binaryByteRow mode.tableTag key.val := by
    cases mode
    all_goals dsimp only [Mode.offset, Mode.tableTag, Verification.shiftBinopRow]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel_left]
  simp only [Setup.fixedRow, dite_eq_left bound, Setup.binaryRow, selected,
    Verification.binaryByteRow, Nat.mod_eq_of_lt keyBound, split]
  cases mode
  all_goals dsimp [row, Mode.operation, Mode.tag, Mode.tableTag, Setup.binaryTag]
  all_goals apply Vector.ext; intro i hi; interval_cases i
  all_goals first
    | rfl
    | change a.toNat ^^^ b.toNat = (a.toFin ^^^ b.toFin).val
      rw [Fin.xor_val]
      exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)).symm

end Airbender.UnifiedReduced.Standard.Construction.Binary

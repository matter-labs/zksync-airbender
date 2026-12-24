module
public import Proven.UnifiedReduced.Standard.Construction.Shift.TableSelection
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Shift
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def helperTuple (a b : BitVec 8) : Vector Nat 10 := #v[a.toNat,b.toNat,a.toNat % 32,0,0,0,0,0,0,8]

theorem helper_row (a b : BitVec 8) : ∃ i : Fin 1048961, helperTuple a b = Setup.fixedRow i := by
  have ha := a.isLt
  have hb := b.isLt
  let key : Fin 65536 := ⟨a.toNat * 256 + b.toNat, by omega⟩
  have bound : key.val + 196865 < 524545 := by have h := key.isLt; omega
  have split : ByteUtils.splitTwoBytes key = (a.toFin,b.toFin) := by
    apply Prod.ext <;> apply Fin.ext
    all_goals dsimp [ByteUtils.splitTwoBytes, key]
    all_goals omega
  have selected : Verification.shiftBinopRow ⟨key.val + 196865, bound⟩ = helperTuple a b := by
    have small := key.isLt
    dsimp only [Verification.shiftBinopRow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_right, Nat.mod_eq_of_lt small, split]
    rfl
  refine ⟨⟨key.val + 196865, by have small := key.isLt; omega⟩, ?_⟩
  simp only [Setup.fixedRow, dite_eq_left bound, Setup.binaryRow, selected]
  rfl

def tuple (position : Fin 4) (byte : BitVec 8) (shift : Fin 32) (op : Fin 8) : Vector Nat 10 :=
  let value := Verification.shiftByteContribution position.val byte.toNat shift.val op.val
  #v[position.val,byte.toNat,shift.val,op.val,value.toNat % 256,value.toNat / 256 % 256,
    value.toNat / 65536 % 256,value.toNat / 16777216 % 256,0,9]

/-- A native shift-byte tuple lies in the captured fixed shift table. -/
theorem fixed_row (position : Fin 4) (byte : BitVec 8) (shift : Fin 32) (op : Fin 8) :
    ∃ i : Fin 1048961, tuple position byte shift op = Setup.fixedRow i := by
  have hp := position.isLt
  have hb := byte.isLt
  have hs := shift.isLt
  have ho := op.isLt
  let key : Fin 262144 := ⟨op.val + 8 * shift.val + 256 * byte.toNat + 65536 * position.val, by omega⟩
  have low : key.val % 8 = op.val := by dsimp [key]; omega
  have shiftEq : key.val / 8 % 32 = shift.val := by dsimp [key]; omega
  have byteEq : key.val / 256 % 256 = byte.toNat := by dsimp [key]; omega
  have positionEq : key.val / 65536 = position.val := by dsimp [key]; omega
  have bound : key.val + 262401 < 524545 := by have h := key.isLt; omega
  have selected : Verification.shiftBinopRow ⟨key.val + 262401, bound⟩ = tuple position byte shift op := by
    rw [select_shift]
    simp only [shiftRow, low, shiftEq, byteEq, positionEq]
    rfl
  refine ⟨⟨key.val + 262401, by have h := key.isLt; omega⟩, ?_⟩
  simp only [Setup.fixedRow, dite_eq_left bound, Setup.binaryRow, selected]
  rfl

end Airbender.UnifiedReduced.Standard.Construction.Shift

module
public import Proven.Compiler.CPUCompleteness.Common.PublicTables
public import Proven.UnifiedReduced.Standard.Construction.Binary.Tables
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.Pooled
public import Proven.UnifiedReduced.Standard.Construction.Shift.Tables

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem native_fixed_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (tuple : Vector Nat 10) (found : ∃ index : Fin 524545, tuple = Verification.shiftBinopRow index) :
    ∃ index, tuple.toList.map (fun n : Nat => (n : F)) = NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index := by
  obtain ⟨index,eq⟩ := found
  obtain ⟨nativeIndex,member⟩ := Common.fixed_member initial program (.pooled .shiftBinop) index
  refine ⟨nativeIndex,?_⟩
  have reduced : Fin.ofNat 524545 index.val = index := by apply Fin.ext; exact Nat.mod_eq_of_lt index.isLt
  simpa only [NativePublicSetup.fixedRow,reduced,eq] using member

end Airbender.Compiler.CPUCompleteness.Shift

namespace Airbender.UnifiedReduced.Standard.Construction.Binary
set_option warningAsError true
set_option maxRecDepth 32768

def nativeRow (mode : Mode) (a b : BitVec 8) : Vector Nat 10 :=
  #v[a.toNat, b.toNat, (mode.operation a b).toNat, 0, 0, 0, 0, 0, 0, mode.tableTag]

/-- The constructed byte-operation tuple is an actual fixed setup row. -/
theorem native_fixed_row (mode : Mode) (a b : BitVec 8) :
    ∃ i : Fin 524545, nativeRow mode a b = Verification.shiftBinopRow i := by
  let key : Fin 65536 := ⟨a.toNat * 256 + b.toNat, by have ha := a.isLt; have hb := b.isLt; omega⟩
  have bound : mode.offset + key.val < 524545 := by
    have small := key.isLt
    cases mode <;> dsimp [Mode.offset] <;> omega
  refine ⟨⟨mode.offset + key.val, bound⟩, ?_⟩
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
  simp only [selected,
    Verification.binaryByteRow, Nat.mod_eq_of_lt keyBound, split]
  cases mode
  all_goals dsimp [nativeRow, Mode.operation, Mode.tableTag]
  all_goals apply Vector.ext; intro i hi; interval_cases i
  all_goals first
    | rfl
    | change a.toNat ^^^ b.toNat = (a.toFin ^^^ b.toFin).val
      rw [Fin.xor_val]
      exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)).symm

end Airbender.UnifiedReduced.Standard.Construction.Binary

namespace Airbender.UnifiedReduced.Standard.Construction.Shift
set_option warningAsError true
set_option maxRecDepth 32768

theorem native_helper_row (a b : BitVec 8) : ∃ i : Fin 524545, helperTuple a b = Verification.shiftBinopRow i := by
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
  exact ⟨⟨key.val + 196865,bound⟩,selected.symm⟩

/-- A native shift-byte tuple lies in the captured fixed shift table. -/
theorem native_fixed_row (position : Fin 4) (byte : BitVec 8) (shift : Fin 32) (op : Fin 8) :
    ∃ i : Fin 524545, tuple position byte shift op = Verification.shiftBinopRow i := by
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
  exact ⟨⟨key.val + 262401,bound⟩,selected.symm⟩

end Airbender.UnifiedReduced.Standard.Construction.Shift

namespace Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
set_option warningAsError true
set_option maxRecDepth 32768

theorem native_sign_row (args : Arguments) : ∃ i : Fin 524545,
    (#v[immediateByte args 1, sign args, 0,0,0,0,0,0,0,3] : Vector Nat 10) = Verification.shiftBinopRow i := by
  have small := immediate_byte_bound args 1
  have fixed : 1 + immediateByte args 1 < 524545 := by omega
  have selected : Verification.shiftBinopRow ⟨1 + immediateByte args 1, fixed⟩ =
      (#v[immediateByte args 1, sign args, 0,0,0,0,0,0,0,3] : Vector Nat 10) := by
    dsimp only [Verification.shiftBinopRow]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rfl
  exact ⟨⟨1 + immediateByte args 1,fixed⟩,selected.symm⟩

end Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate

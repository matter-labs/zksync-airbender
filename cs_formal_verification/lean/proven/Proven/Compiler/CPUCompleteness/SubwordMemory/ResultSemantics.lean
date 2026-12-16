module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Core
public import Proven.SubwordMemory.Stores

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def byteOffset (args : Arguments) : Nat := (lowFlag args).toNat+2*(highFlag args).toNat

theorem byte_offset (args : Arguments) : byteOffset args = address args%4 := by
  rw [byteOffset,low_flag,high_flag]
  dsimp only [lowBit,highBit]
  omega

theorem flags_aligned (mode : Mode) (args : Arguments) (conditions : Conditions mode args) :
    mode.byte = false → lowFlag args = false := by
  intro aligned
  simp [lowFlag,conditions.halfAligned aligned]

theorem load_result (mode : Mode) (rom : Nat → BitVec 32) (args : Arguments)
    (conditions : Conditions mode args) (load : mode.store = false) :
    result mode rom args = RV.extendLoad mode.signed
      ((readWord rom args >>> (8*byteOffset args)).setWidth (8*(if mode.byte then 1 else 2))) := by
  have extended := Verification.rv_subword_packed_extension mode.byte mode.signed (lowFlag args)
    (half args (readWord rom args)) (half_bound args _)
  have halfEq : (if highFlag args then (Word.ofBitVec (readWord rom args)).hi
      else (Word.ofBitVec (readWord rom args)).lo) = half args (readWord rom args) := rfl
  have slice := Verification.subword_extract mode.byte (highFlag args) (lowFlag args)
    (Word.ofBitVec (readWord rom args)) (Word.ofBitVec_bound _) (flags_aligned mode args conditions)
  rw [Word.ofBitVec_roundtrip,halfEq] at slice
  change (if mode.store then storeData mode args else loadData mode rom args).toBitVec = _
  rw [load]
  simp only [Bool.false_eq_true,ite_false]
  have extension : (loadData mode rom args).toBitVec =
      if mode.byte then RV.extendLoad mode.signed (BitVec.ofNat 8 (half args (readWord rom args)/(if lowFlag args then 256 else 1)))
      else RV.extendLoad mode.signed (BitVec.ofNat 16 (half args (readWord rom args))) := by
    simpa only [loadData,loadKey,flag_toNat] using extended.2
  rw [extension]
  cases byte : mode.byte
  · simp only [byte,Bool.false_eq_true,ite_false] at slice
    change _ = RV.extendLoad mode.signed ((readWord rom args >>> (8*byteOffset args)).setWidth 16)
    simpa only [byte,Bool.false_eq_true,ite_false,byteOffset,flag_toNat] using
      (congrArg (RV.extendLoad mode.signed) slice).symm
  · simp only [byte,ite_true] at slice
    change _ = RV.extendLoad mode.signed ((readWord rom args >>> (8*byteOffset args)).setWidth 8)
    simpa only [byte,ite_true,byteOffset,flag_toNat] using
      (congrArg (RV.extendLoad mode.signed) slice).symm

theorem output_word (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    (Word.mk (assignment mode s args output 33).val (assignment mode s args output 34).val).toBitVec = output := by
  rw [assignment_primary mode s args output 33 (by decide) (by decide),
    assignment_primary mode s args output 34 (by decide) (by decide)]
  change (Word.mk (((output.toNat%65536 : Nat) : F)).val (((output.toNat/65536 : Nat) : F)).val).toBitVec = output
  have low : output.toNat%65536 < babyBearModulus := lt_trans (Nat.mod_lt _ (by decide)) (by decide : 65536 < babyBearModulus)
  have high : output.toNat/65536 < babyBearModulus := by have bound := output.isLt; change _ < 4294967296 at bound; change _ < 2013265921; omega
  rw [ZMod.val_natCast_of_lt low,ZMod.val_natCast_of_lt high]
  exact Word.ofBitVec_roundtrip output

theorem flag_field (flag : Bool) : ((flag.toNat : Nat) : F) = if flag then 1 else 0 := by cases flag <;> rfl

theorem store_encoding (mode : Mode) (rom : Nat → BitVec 32) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (conditions : Conditions mode args) (pcFits : s.pc+4 < 4294967296) (store : mode.store = true) :
    ∀ i : Fin 4, (result mode rom args).extractLsb' (8*i.val) 8 =
      if byteOffset args ≤ i.val ∧ i.val < byteOffset args+(if mode.byte then 1 else 2)
      then (args.second.setWidth (8*(if mode.byte then 1 else 2))).extractLsb' (8*(i.val-byteOffset args)) 8
      else args.old.extractLsb' (8*i.val) 8 := by
  let w := assignment mode s args (result mode rom args)
  have active : w 4 = 1 := rfl
  have storing : w 10 = 1 := by change ((mode.store.toNat : Nat) : F) = 1; rw [store]; rfl
  have ram : w 41 = 0 := by change (romBit args : F) = 0; rw [conditions.storeRam store]; rfl
  have selected : w 11 = if mode.byte then 1 else 0 := flag_field _
  have bit0 : w 35 = if lowFlag args then 1 else 0 := by
    change (lowBit args : F) = _
    rw [← low_flag]
    exact flag_field _
  have bit1 : w 36 = if highFlag args then 1 else 0 := by
    change (highBit args : F) = _
    rw [← high_flag]
    exact flag_field _
  have encoded := Airbender.SubwordMemory.Proofs.store_byte_encoding (p := babyBearModulus) (by decide : 262144 < babyBearModulus)
    (program := rom) (w := w) («source» := Word.ofBitVec args.second) (old := Word.ofBitVec args.old)
    mode.byte (lowFlag args) (highFlag args) (source_core rom mode s args conditions pcFits)
    active storing ram selected bit0 bit1 ⟨rfl,rfl,rfl⟩
    (Word.ofBitVec_bound _) (Word.ofBitVec_bound _) (flags_aligned mode args conditions)
  dsimp only at encoded
  rw [output_word,Word.ofBitVec_roundtrip,Word.ofBitVec_roundtrip] at encoded
  simpa only [byteOffset,flag_toNat] using encoded

end Airbender.Compiler.CPUCompleteness.SubwordMemory

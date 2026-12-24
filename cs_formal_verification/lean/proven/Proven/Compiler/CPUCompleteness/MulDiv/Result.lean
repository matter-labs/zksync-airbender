module
public import Proven.Compiler.CPUCompleteness.MulDiv.Natural

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem nat_word_bits (n : Nat) : (natWord n).toBitVec = BitVec.ofNat 32 n := by
  rw [Word.toBitVec,nat_word_value]

theorem total_multiplication (mode : Mode) (args : Arguments) (mul : mode.division = false) :
    (qword mode args).value*(dword args).value+(rword mode args).value = args.left.toNat*args.right.toNat := by
  rw [qword_multiplication mode args mul,rword_multiplication mode args mul]
  change (Word.ofBitVec args.left).value*(Word.ofBitVec args.right).value+0 = _
  rw [Word.ofBitVec_value,Word.ofBitVec_value,Nat.add_zero]

theorem low_bits (mode : Mode) (args : Arguments) :
    (low mode args).toBitVec = BitVec.ofNat 32
      (((qword mode args).value*(dword args).value+(rword mode args).value)%4294967296) := nat_word_bits _

theorem high_bits (mode : Mode) (args : Arguments) :
    (high mode args).toBitVec = BitVec.ofNat 32
      (((qword mode args).value*(dword args).value+(rword mode args).value)/4294967296) := nat_word_bits _

theorem output_bits (mode : Mode) (args : Arguments) :
    (output mode args).toBitVec = RV.alu mode.op args.left args.right := by
  cases mode
  · change (low .mul args).toBitVec = _
    rw [low_bits,total_multiplication .mul args rfl]
    simpa [RV.alu,Mode.op,BitVec.ofNat_toNat,wordModulus] using
      Airbender.MulDiv.Proofs.rv_mul_bits args.left.toNat args.right.toNat
  · change (high .mulhu args).toBitVec = _
    rw [high_bits,total_multiplication .mulhu args rfl]
    simpa [RV.alu,Mode.op,BitVec.ofNat_toNat,wordModulus] using
      Airbender.MulDiv.Proofs.rv_mulhu_bits args.left.isLt args.right.isLt
  · change (natWord (quotient .divu args)).toBitVec = _
    rw [nat_word_bits]
    simpa [RV.alu,Mode.op,quotient,Mode.division,BitVec.ofNat_toNat] using
      Airbender.MulDiv.Proofs.rv_divu_bits args.left.isLt args.right.isLt
  · change (natWord (remainder .remu args)).toBitVec = _
    rw [nat_word_bits]
    simpa [RV.alu,Mode.op,remainder,Mode.division,BitVec.ofNat_toNat] using
      Airbender.MulDiv.Proofs.rv_remu_bits args.left.isLt args.right.isLt

end Airbender.Compiler.CPUCompleteness.MulDiv

module
public import Proven.Compiler.CPUCompleteness.AddSub.Certificate
public import Proven.Trace.Construction.ProgramImage

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The native decoder row at an actual supported public program entry. -/
theorem decoder_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (entry : RVMachineProgramEntry) (family : entry.data.family = .pooled .addSub)
    (bounded : entry.pc.toNat < 4194304)
    (slot : rvMachineProgramSlot program (entry.pc.toNat/4) = some entry) :
    ∃ index, NativePublicSetup.payload (.pooled .addSub)
      ((entry.data.row entry.pc).map (fun n : Nat => (n : F))) =
      NativePublicSetup.rows initial program (.pooled .addSub) 0 index := by
  have wordBound : entry.pc.toNat/4 < 1048576 := by omega
  have room : 1048576 ≤ Captures.AddSub.imported.circuit.trace_len := by decide +kernel
  refine ⟨⟨entry.pc.toNat/4,wordBound.trans_le room⟩,?_⟩
  change NativePublicSetup.payload (.pooled .addSub) _ =
    NativePublicSetup.genericRow (.pooled .addSub) initial program (entry.pc.toNat/4)
  unfold NativePublicSetup.genericRow
  change NativePublicSetup.payload (.pooled .addSub) _ =
    if entry.pc.toNat/4 < 0 then _ else
      if entry.pc.toNat/4-0 < 1048576 then NativePublicSetup.decoderRow (.pooled .addSub) program (entry.pc.toNat/4-0) else _
  rw [ite_eq_right (Nat.not_lt_zero _),Nat.sub_zero,ite_eq_left wordBound]
  unfold NativePublicSetup.decoderRow
  rw [slot]
  simp only [Option.map_some,Option.getD_some,NativePublicSetup.programRow,family,↓reduceIte,
    NativePublicSetup.tagged,NativePublicSetup.payload,Bool.false_eq_true,List.append_nil]

end Airbender.Compiler.CPUCompleteness.AddSub

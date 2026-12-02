module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUWitnesses.Common
public import Proven.Trace.Construction.ProgramImage

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Common
open Trace NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem scalar_capacity (family : RVMachineDecoderFamily) :
    524288 ≤ (NativeLookups.circuitFor family).trace_len := by
  cases family with
  | pooled family => cases family <;> decide +kernel
  | unified => decide +kernel

theorem scalar_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (family : RVMachineDecoderFamily) (group : Fin 3) (value : F)
    (kind : group = 1 ∨ group = 2) (bound : value.val < if group = 1 then 65536 else 524288) :
    ∃ index, [value] = NativePublicSetup.rows initial program family group index := by
  rcases kind with rfl | rfl
  · change value.val < 65536 at bound
    refine ⟨⟨value.val,lt_of_lt_of_le (by omega : value.val < 524288) (scalar_capacity family)⟩,?_⟩
    change [value] = [if value.val < 65536 then (value.val : F) else 0]
    rw [ite_eq_left bound,ZMod.natCast_zmod_val]
  · change value.val < 524288 at bound
    refine ⟨⟨value.val,bound.trans_le (scalar_capacity family)⟩,?_⟩
    change [value] = [if value.val < 524288 then (value.val : F) else 0]
    rw [ite_eq_left bound,ZMod.natCast_zmod_val]

theorem decoder_capacity (family : RVMachineDecoderFamily) :
    (NativeLookups.circuitFor family).offset_for_decoder_table+1048576 ≤ (NativeLookups.circuitFor family).trace_len := by
  cases family with
  | pooled family => cases family <;> decide +kernel
  | unified => decide +kernel

theorem decoder_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (entry : RVMachineProgramEntry) (family : RVMachineDecoderFamily) (selected : entry.data.family = family)
    (bounded : entry.pc.toNat < 4194304)
    (slot : rvMachineProgramSlot program (entry.pc.toNat/4) = some entry) :
    ∃ index, NativePublicSetup.payload family ((entry.data.row entry.pc).map (fun n : Nat => (n : F))) =
      NativePublicSetup.rows initial program family 0 index := by
  let offset := (NativeLookups.circuitFor family).offset_for_decoder_table
  have wordBound : entry.pc.toNat/4 < 1048576 := by omega
  have room := decoder_capacity family
  refine ⟨⟨offset+entry.pc.toNat/4,by dsimp [offset]; omega⟩,?_⟩
  change NativePublicSetup.payload family _ = NativePublicSetup.genericRow family initial program (offset+entry.pc.toNat/4)
  unfold NativePublicSetup.genericRow
  rw [ite_eq_right (by dsimp [offset]; omega),Nat.add_sub_cancel_left,ite_eq_left wordBound]
  unfold NativePublicSetup.decoderRow
  rw [slot]
  simp only [Option.map_some,Option.getD_some,NativePublicSetup.programRow,selected,↓reduceIte,NativePublicSetup.payload]
  by_cases tag : NativePublicSetup.tagged family = true <;> simp [tag]

theorem fixed_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (family : RVMachineDecoderFamily) (index : Fin (NativeLookups.circuitFor family).offset_for_decoder_table) :
    ∃ nativeIndex, NativePublicSetup.fixedRow family (ROM.wordsRV initial) index.val =
      NativePublicSetup.rows initial program family 0 nativeIndex := by
  have room := decoder_capacity family
  refine ⟨⟨index.val,by have bound := index.isLt; omega⟩,?_⟩
  change _ = NativePublicSetup.genericRow family initial program index.val
  unfold NativePublicSetup.genericRow
  rw [ite_eq_left index.isLt]

end Airbender.Compiler.CPUCompleteness.Common

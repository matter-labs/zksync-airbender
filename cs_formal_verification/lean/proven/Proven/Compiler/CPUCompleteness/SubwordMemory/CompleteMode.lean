module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Execution
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Decoder
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Boundary
public import Proven.Compiler.CPUCompleteness.Common.PublicTables

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem complete_mode (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : mode.store = false → rd ≠ 0)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (mode.instruction rd rs1 rs2 offset) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .subwordMemory (mode.instruction rd rs1 rs2 offset) before after time history entry native := by
  let s := parameters mode before time history rd rs1 rs2 offset
  let args := stateArguments mode before rd rs1 rs2 offset
  let value := result mode (ROM.wordsRV before) args
  have conditions := state_conditions mode before after rd rs1 rs2 offset nonzero premises.fetched premises.stepped
  let entry : RVMachineProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,decoderData mode rd rs1 rs2 offset⟩
  have execution := Construction.FieldAgreement.execution .babyBear before after _ premises.fetched premises.stepped
  have fetch : rvProgramFetchAllowed before.pc := by
    change before.pc.toNat < RV.ROM_END ∧ before.pc.toNat%4 = 0
    exact ⟨by have bound := execution.2.1; change _ ≤ RV.ROM_END at bound; omega,execution.1⟩
  have built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry := by
    simp [rvMachineProgramEntryWith,fetch,premises.fetched,decoder_fields mode rd rs1 rs2 offset nonzero,entry]
  have programImage := AddSub.singleton_image built
  have decoder := Common.decoder_member before [entry] entry (.pooled .subwordMemory) rfl
    (by exact fetch.1) (Construction.ProgramImage.slot programImage entry (List.mem_singleton_self _))
  have decoderMember : ∃ index, CPUWitnesses.SubwordMemory.sourceFields10 (assignment mode s args value) =
      NativePublicSetup.rows before [entry] (.pooled .subwordMemory) 0 index := by
    obtain ⟨index,member⟩ := decoder
    exact ⟨index,(decoder_query mode before time history rd rs1 rs2 offset value).trans member⟩
  let native := buildNative before [entry] mode s args conditions (AddSub.pc_fits premises)
    premises.clock (parameters_earlier mode before time history rd rs1 rs2 offset premises.history) premises.capacity decoderMember
  have agreed := agreement mode before after time history rd rs1 rs2 offset nonzero premises
  refine ⟨entry,native,⟨built,rfl,rfl,?_,?_,?_⟩⟩
  · exact start_boundary mode before time history rd rs1 rs2 offset value
  · rw [agreed.1]
    exact finish_boundary mode before time history rd rs1 rs2 offset value (AddSub.pc_fits premises)
  · refine ⟨rs1,ports mode before rd rs1 rs2 offset 1,ports mode before rd rs1 rs2 offset 2,value,
      Construction.CellUpdate.update before (ports mode before rd rs1 rs2 offset 2) value,?_,
      Construction.CellUpdate.applies _ _ _,?_⟩
    · change (⟨.subwordMemory,assignment mode s args value⟩ : Row babyBearModulus PooledFamily).memorySteps = _
      rw [memory_unpacked]
      exact (Construction.CellView.steps_congr _ _ (state_columns mode before time history rd rs1 rs2 offset value)).trans
        ((Construction.CellView.steps_bank _ premises.clock).trans (AddSub.tokens before history time rs1 _ _ value))
    · have reading : (mode.instruction rd rs1 rs2 offset).readsInput = false := by cases mode <;> rfl
      rw [reading]
      exact agreed.2

end Airbender.Compiler.CPUCompleteness.SubwordMemory

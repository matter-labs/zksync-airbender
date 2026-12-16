module
public import Proven.Compiler.CPUCompleteness.MulDiv.Execution
public import Proven.Compiler.CPUCompleteness.MulDiv.Decoder
public import Proven.Compiler.CPUCompleteness.MulDiv.Boundary
public import Proven.Compiler.CPUCompleteness.MulDiv.Certificate

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem complete_mode (mode : Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (mode.instruction rd rs1 rs2) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .mulDiv (mode.instruction rd rs1 rs2) before after time history entry native := by
  let s := parameters before time history rd rs1 rs2
  let args := stateArguments before rd rs1 rs2
  let value := (output mode args).toBitVec
  let entry : RVMachineProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,decoderData mode rd rs1 rs2⟩
  have execution := Construction.FieldAgreement.execution .babyBear before after _ premises.fetched premises.stepped
  have fetch : rvProgramFetchAllowed before.pc := by
    change before.pc.toNat < RV.ROM_END ∧ before.pc.toNat%4 = 0
    exact ⟨by have bound := execution.2.1; change _ ≤ RV.ROM_END at bound; omega,execution.1⟩
  have built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry := by
    simp [rvMachineProgramEntryWith,fetch,premises.fetched,decoder_fields mode rd rs1 rs2 nonzero,entry]
  have programImage := AddSub.singleton_image built
  have decoder := Common.decoder_member before [entry] entry (.pooled .mulDiv) rfl
    (by exact fetch.1) (Construction.ProgramImage.slot programImage entry (List.mem_singleton_self _))
  have decoderMember : ∃ index, CPUWitnesses.MulDiv.sourceFields14 (assignment mode s args) =
      NativePublicSetup.rows before [entry] (.pooled .mulDiv) 0 index := by
    obtain ⟨index,member⟩ := decoder
    exact ⟨index,(decoder_query mode before time history rd rs1 rs2).trans member⟩
  let native := buildNative before [entry] mode s args (AddSub.pc_fits premises)
    premises.clock (parameters_earlier before time history rd rs1 rs2 premises.history) premises.capacity decoderMember
  have agreed := agreement mode before after time history rd rs1 rs2 premises
  refine ⟨entry,native,⟨built,rfl,rfl,?_,?_,?_⟩⟩
  · exact start_boundary mode before time history rd rs1 rs2
  · rw [agreed.1]
    exact finish_boundary mode before time history rd rs1 rs2 (AddSub.pc_fits premises)
  · refine ⟨rs1,.register rs2,.register rd,value,Construction.CellUpdate.update before (.register rd) value,?_,
      Construction.CellUpdate.applies _ _ _,?_⟩
    · change (⟨.mulDiv,assignment mode s args⟩ : Row babyBearModulus PooledFamily).memorySteps = _
      rw [memory_unpacked]
      exact (Construction.CellView.steps_congr _ _ (state_columns mode before time history rd rs1 rs2)).trans
        ((Construction.CellView.steps_bank _ premises.clock).trans (AddSub.tokens before history time rs1 _ _ value))
    · exact agreed.2

end Airbender.Compiler.CPUCompleteness.MulDiv

module
public import Proven.Compiler.CPUCompleteness.Shift.Certificate
public import Proven.Compiler.CPUCompleteness.Shift.Memory
public import Proven.Compiler.CPUCompleteness.Shift.DecoderView
public import Proven.Compiler.CPUCompleteness.AddSub.Arithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem complete_of_frame (mode : Mode) (instruction : RV.Instr) (before after : RV.State)
    (time : Nat) (history : Cell → Nat) (premises : Inputs instruction before after time history)
    (cert : Construction.FieldRow.Certificate .babyBear AddSub.registers before after (AddSub.initialImage before history) time)
    (compatible : Compatible mode cert.assignment) (read : cert.read = instruction.readsInput)
    (data : RVMachineDecoderData) (family : data.family = .pooled .shiftBinop)
    (projected : rvMachineDecoderFields .unrolledFullUnsigned instruction = some data)
    (query : nativeDecoderQuery Airbender.ShiftBinop.importedConstraintsTraceColumns
      Airbender.ShiftBinop.importedConstraintsDecoderColumns (project mode cert.assignment) =
        (data.row before.pc).map (fun n : Nat => (n : F)))
    (fixed : ∀ program : List RVMachineProgramEntry, ∀ slot, ∃ index,
      fixedFields mode cert.assignment slot = NativePublicSetup.rows before program (.pooled .shiftBinop) 0 index) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .shiftBinop instruction before after time history entry native := by
  have fetch := Machine.Proofs.machine_entry_fetch (AddSub.singleton_image cert.built) cert.entry (List.mem_singleton_self _)
  have pc := Construction.ProgramImage.entry_pc cert.built
  rw [pc] at fetch
  let entry : RVMachineProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,data⟩
  have built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry := by
    simp [rvMachineProgramEntryWith,rvProgramFetchAllowed,fetch.1,premises.fetched,projected,entry]
  have core : FlatOperation.ConstraintsHoldFlat (Verification.environment cert.assignment)
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV before))) := cert.core
  have clocks := Verification.holds_of_sublist cert.satisfies (List.sublist_append_right _ _)
  have decoder := Common.decoder_member before [entry] entry (.pooled .shiftBinop) family fetch.1.1
    (Construction.ProgramImage.slot (AddSub.singleton_image built) entry (List.mem_singleton_self _))
  have decoderMember : ∃ index, CPUWitnesses.ShiftBinop.sourceFields8 (project mode cert.assignment) =
      NativePublicSetup.rows before [entry] (.pooled .shiftBinop) 0 index := by
    obtain ⟨index,member⟩ := decoder
    refine ⟨index,?_⟩
    rw [decoder_view,query]
    exact member
  let native := buildNative before [entry] mode (Setup.tableWith (ROM.wordsRV before)) cert.assignment compatible core clocks (fixed [entry]) decoderMember
  refine ⟨entry,native,⟨built,family,rfl,?_,?_,?_⟩⟩
  · exact (boundary_projection mode cert.assignment).1.trans cert.start
  · exact (boundary_projection mode cert.assignment).2.trans cert.finish_after
  · refine ⟨cert.first,cert.second,cert.third,cert.value,Construction.CellUpdate.update before cert.third cert.value,?_,
      Construction.CellUpdate.applies before cert.third cert.value,?_⟩
    · change (⟨.shiftBinop,project mode cert.assignment⟩ : Row babyBearModulus PooledFamily).memorySteps = _
      rw [memory_projection mode cert.assignment compatible _ core]
      change (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
        (readToken cert.assignment port,writeToken UnifiedReduced.importedConstraintsTraceColumns cert.assignment port)) = _
      exact (Construction.CellView.imported_tokens cert.assignment
        (Construction.CellTokens.view (AddSub.initialImage before history) time cert.first cert.second cert.third cert.value)
        premises.clock cert.columns).trans (AddSub.tokens before history time cert.first cert.second cert.third cert.value)
    · rw [cert.pc,← read]
      exact cert.agreement

end Airbender.Compiler.CPUCompleteness.Shift

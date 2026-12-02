module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.AddSub.Frame

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable def initialImage (before : RV.State) (history : Cell → Nat) : Construction.TimedMemory.Image :=
  fun cell => (history cell,(cell.readRV before).getD 0)

def registers : List Cell := (List.finRange 32).map (fun i => Cell.register (BitVec.ofNat 5 i.val))

theorem register_mem (reg : RV.Reg) : Cell.register reg ∈ registers := by
  exact List.mem_map.mpr ⟨⟨reg.toNat,reg.isLt⟩,List.mem_finRange _,by simp⟩

theorem registers_aligned : ∀ cell ∈ registers, cell.Aligned := by
  intro cell member
  obtain ⟨reg,_,rfl⟩ := List.mem_map.mp member
  trivial

theorem register_consistent (before : RV.State) (history : Cell → Nat) :
    Construction.CellUpdate.Consistent registers before (initialImage before history) := by
  intro cell member
  obtain ⟨reg,_,rfl⟩ := List.mem_map.mp member
  rfl

theorem tokens (before : RV.State) (history : Cell → Nat) (time : Nat)
    (first : RV.Reg) (second third : Cell) (value : BitVec 32) :
    (Construction.CellTokens.view (initialImage before history) time first second third value).tokens =
      steps before history time ![.register first,second,third] value := by
  simp [Construction.CellTokens.view,Construction.CellView.View.tokens,Construction.CellView.View.ports,
    Construction.CellSchedule.previous,Construction.CellSchedule.afterFirst,Construction.CellSchedule.afterSecond,
    Construction.CellSchedule.firstWrite,Construction.CellSchedule.secondWrite,Construction.CellSchedule.refresh,
    Construction.RegisterSchedule.refresh,Construction.TimedMemory.Write.apply,
    initialImage,steps,previous,token,clock,Trace.clock,Trace.timestampBase,wordCode,Construction.Registers.code,Arithmetic.Word.ofBitVec,Arithmetic.limbBase,
    Construction.Clock.encode]
  split_ifs <;> simp_all

theorem complete_of_frame (instruction : RV.Instr) (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs instruction before after time history)
    (cert : Construction.FieldRow.Certificate .babyBear registers before after (initialImage before history) time)
    (read : cert.read = instruction.readsInput)
    (fields : ∃ data, rvMachineDecoderFields .unrolledFullUnsigned instruction = some data ∧
      data.family = .pooled .addSub) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .addSub instruction before after time history entry native := by
  obtain ⟨data,projected,family⟩ := fields
  have fetch := Machine.Proofs.machine_entry_fetch (by
    simp [rvMachineProgramImage,cert.built] : rvMachineProgramImage .unified before [before.pc] = some [cert.entry])
    cert.entry (List.mem_singleton_self _)
  have pc := Construction.ProgramImage.entry_pc cert.built
  rw [pc] at fetch
  let entry : RVMachineProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,data⟩
  have built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry := by
    simp [rvMachineProgramEntryWith,rvProgramFetchAllowed,fetch.1,premises.fetched,projected,entry]
  let native := buildFrame cert entry built family
  have core : FlatOperation.ConstraintsHoldFlat (Verification.environment cert.assignment)
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV before))) := cert.core
  have holds : ∀ e ∈ Airbender.Compiler.CPUCompleteness.AddSub.source,
      e.eval (Verification.environment cert.assignment) = 0 := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  have inactive := frame_inactive cert (frame_metadata cert entry built family).2
  have boundaries := boundary_projection cert.assignment
  refine ⟨entry,native,⟨built,family,rfl,?_,?_,?_⟩⟩
  · exact boundaries.1.trans cert.start
  · exact boundaries.2.trans cert.finish_after
  · refine ⟨cert.first,cert.second,cert.third,cert.value,Construction.CellUpdate.update before cert.third cert.value,?_,
      Construction.CellUpdate.applies before cert.third cert.value,?_⟩
    · change (⟨.addSub,project cert.assignment⟩ : Row babyBearModulus PooledFamily).memorySteps = _
      rw [memory_projection cert.assignment cert.active inactive holds]
      change (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
        (readToken cert.assignment port,writeToken UnifiedReduced.importedConstraintsTraceColumns cert.assignment port)) = _
      exact (Construction.CellView.imported_tokens cert.assignment
        (Construction.CellTokens.view (initialImage before history) time cert.first cert.second cert.third cert.value)
        premises.clock cert.columns).trans (tokens before history time cert.first cert.second cert.third cert.value)
    · rw [cert.pc,← read]
      exact cert.agreement

end Airbender.Compiler.CPUCompleteness.AddSub

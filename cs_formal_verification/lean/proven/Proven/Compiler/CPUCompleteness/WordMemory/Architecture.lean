module
public import Proven.Compiler.CPUCompleteness.WordMemory.Certificate
public import Proven.Compiler.CPUCompleteness.WordMemory.Memory
public import Proven.Compiler.CPUCompleteness.WordMemory.ROMLookup
public import Proven.Compiler.CPUCompleteness.WordMemory.DecoderView
public import Proven.Compiler.CPUCompleteness.AddSub.Arithmetic
public import Proven.UnifiedReduced.Standard.Construction.Memory.FieldRow
public import Proven.Trace.Construction.CellInitial

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem complete (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : store = false → rd ≠ 0)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (Memory.instruction store rd rs1 rs2 offset) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .wordMemory (Memory.instruction store rd rs1 rs2 offset) before after time history entry native := by
  let image := AddSub.initialImage before history
  let ports := Memory.ports before store rd rs1 rs2 offset
  let cells := (List.finRange 3).map ports
  have conditions := Memory.conditions_field .babyBear before after store rd rs1 rs2 offset 0 nonzero premises.fetched premises.stepped
  have addressAligned : (Cell.ram (Memory.addressWord before rs1 offset)).Aligned := by
    change (Memory.addressWord before rs1 offset).toNat%4 = 0
    simpa only [Memory.address_arguments] using conditions.1
  have inside : ∀ i, ports i ∈ cells := by intro i; exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  have alignedCells : ∀ cell ∈ cells, cell.Aligned := by
    intro cell member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    fin_cases i <;> cases store
    all_goals trivial
  have consistent : Trace.Construction.CellUpdate.Consistent cells before image := by
    intro cell member
    obtain ⟨value,read⟩ := Trace.Construction.CellInitial.readable before cell (alignedCells cell member)
    simp only [image,AddSub.initialImage,read,Option.getD_some]
  let previous := Trace.Construction.CellSchedule.previous image time ports
  let args := Memory.arguments before store rd rs1 rs2 offset (Memory.memoryWord before image rs1 offset)
  let cert := Memory.buildFieldRow .babyBear cells before after image time store rd rs1 rs2 offset nonzero
    consistent inside alignedCells premises.history (AddSub.pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  have inactive : ∀ i, 10 ≤ i → i < 28 → cert.assignment i = 0 := by
    intro i lower upper
    interval_cases i <;> cases store <;> rfl
  have partition : cert.assignment 28 = 1-cert.assignment 29 := by
    cases store
    · change (1 : F) = 1-0; ring
    · change (0 : F) = 1-1; ring
  let data : RVMachineDecoderData := ⟨.pooled .wordMemory,rs1.toNat,(if store then rs2.toNat else 0),
    (if store then 0 else rd.toNat),Arithmetic.Word.ofBitVec offset,store.toNat,0⟩
  let entry : RVMachineProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,data⟩
  have projected : rvMachineDecoderFields .unrolledFullUnsigned (Memory.instruction store rd rs1 rs2 offset) = some data := by
    cases store
    · have nz : rd ≠ 0#5 := nonzero rfl
      simp [data,Memory.instruction,rvMachineDecoderFields,rvMachineExtraFields,rvPooledDecoderFields,Trace.rvDecoderFields,
        pooledArithmeticFamily,DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,nz,Option.orElse]
    · simp [data,Memory.instruction,rvMachineDecoderFields,rvMachineExtraFields,rvPooledDecoderFields,Trace.rvDecoderFields,
        pooledArithmeticFamily,DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,Option.orElse]
  have execution := Trace.Construction.FieldAgreement.execution .babyBear before after _ premises.fetched premises.stepped
  have fetch : rvProgramFetchAllowed before.pc := by
    change before.pc.toNat < RV.ROM_END ∧ before.pc.toNat%4 = 0
    exact ⟨by have bound := execution.2.1; change _ ≤ RV.ROM_END at bound; omega,execution.1⟩
  have built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry := by
    simp [rvMachineProgramEntryWith,fetch,premises.fetched,projected,entry]
  have programImage := AddSub.singleton_image built
  have query : CPUWitnesses.WordMemory.sourceFields8 (project cert.assignment) =
      NativePublicSetup.payload (.pooled .wordMemory) ((entry.data.row entry.pc).map (fun n : Nat => (n : F))) := by
    have values : (#v[cert.assignment 0,cert.assignment 1,cert.assignment 5,cert.assignment 6,cert.assignment 7,
        cert.assignment 8,cert.assignment 9,0,cert.assignment 29] : Vector F 9) =
        (entry.data.row entry.pc).map (fun n : Nat => (n : F)) := by
      cases store <;> apply Vector.ext <;> intro i hi <;> interval_cases i
      all_goals simp only [Vector.getElem_map,entry,data,RVMachineDecoderData.row]
      all_goals rfl
    rw [decoder_view,decoder_query,values]
  have decoder := Common.decoder_member before [entry] entry (.pooled .wordMemory) rfl
    (by exact fetch.1) (Trace.Construction.ProgramImage.slot programImage entry (List.mem_singleton_self _))
  have decoderMember : ∃ index, CPUWitnesses.WordMemory.sourceFields8 (project cert.assignment) =
      NativePublicSetup.rows before [entry] (.pooled .wordMemory) 0 index := by
    obtain ⟨index,member⟩ := decoder
    exact ⟨index,query.trans member⟩
  have rom := rom_member before [entry] store (Memory.parameters before time previous store rd rs1 rs2) args
    (Memory.conditions_field .babyBear before after store rd rs1 rs2 offset (Memory.memoryWord before image rs1 offset)
      nonzero premises.fetched premises.stepped).1
  have core : FlatOperation.ConstraintsHoldFlat (Verification.environment cert.assignment)
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV before))) := cert.core
  have clocks := Verification.holds_of_sublist cert.satisfies (List.sublist_append_right _ _)
  let native := buildNative before [entry] (Setup.tableWith (ROM.wordsRV before)) cert.assignment cert.active inactive partition core clocks rom decoderMember
  refine ⟨entry,native,⟨built,rfl,rfl,?_,?_,?_⟩⟩
  · exact (boundary_projection cert.assignment).1.trans cert.start
  · exact (boundary_projection cert.assignment).2.trans cert.finish_after
  · refine ⟨cert.first,cert.second,cert.third,cert.value,Trace.Construction.CellUpdate.update before cert.third cert.value,?_,
      Trace.Construction.CellUpdate.applies before cert.third cert.value,?_⟩
    · change (⟨.wordMemory,project cert.assignment⟩ : Row babyBearModulus PooledFamily).memorySteps = _
      rw [memory_projection cert.assignment partition]
      change (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
        (readToken cert.assignment port,writeToken UnifiedReduced.importedConstraintsTraceColumns cert.assignment port)) = _
      exact (Trace.Construction.CellView.imported_tokens cert.assignment
        (Trace.Construction.CellTokens.view image time cert.first cert.second cert.third cert.value)
        premises.clock cert.columns).trans (AddSub.tokens before history time cert.first cert.second cert.third cert.value)
    · have reading : (Memory.instruction store rd rs1 rs2 offset).readsInput = false := by cases store <;> rfl
      rw [cert.pc,reading]
      exact cert.agreement

end Airbender.Compiler.CPUCompleteness.WordMemory

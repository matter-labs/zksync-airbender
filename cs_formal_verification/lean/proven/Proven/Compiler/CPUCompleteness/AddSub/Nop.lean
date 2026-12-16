module
public import Proven.Compiler.CPUCompleteness.AddSub.Modular
public import Proven.Compiler.CPUCompleteness.AddSub.NopSemantics

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

private theorem default_execution (before : RV.State) (instruction : RV.Instr) :
    RV.execAt RV.ROM_END before instruction = RV.exec before instruction := by cases instruction <;> rfl

theorem discard_complete : AddSubDiscardCompletenessClaim := by
  intro instruction projected before after time history premises
  have execution := Construction.FieldAgreement.execution .babyBear before after instruction premises.fetched premises.stepped
  have actual : RV.exec before instruction = some after := (default_execution before instruction).symm.trans execution.2.2
  obtain ⟨next,step,agreement⟩ := nop_execution before instruction projected
  rw [actual] at step
  obtain rfl := Option.some.inj step
  have afterPC : after.pc = before.pc+4 := agreement.1
  have reading := nop_reads_false instruction projected
  let image := initialImage before history
  let regs := fun _ : Fin 3 => (0 : RV.Reg)
  let previous := Construction.RegisterSchedule.previous image time regs
  let logical := Standard.Construction.Nop.logicalWith .babyBear before time previous
  let entry : RVMachineProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,nopData⟩
  have fetch : rvProgramFetchAllowed before.pc := by
    change before.pc.toNat < RV.ROM_END ∧ before.pc.toNat%4 = 0
    exact ⟨by have bound := execution.2.1; change _ ≤ RV.ROM_END at bound; omega,execution.1⟩
  have built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry := by
    simp [rvMachineProgramEntryWith,fetch,premises.fetched,projected,entry]
  have holds := Standard.Construction.Nop.source_holds (Standard.Construction.Nop.parameters before time previous)
    (pc_fits premises) premises.clock premises.capacity
    (Construction.RegisterSchedule.previous_earlier image time regs premises.history) .babyBear (ROM.wordsRV before)
  have core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV before))) :=
    Construction.FieldRow.core_of_satisfies .babyBear before logical holds
  have clocks := Verification.holds_of_sublist holds (List.sublist_append_right _ _)
  have active : logical 4 = 1 := rfl
  have query : nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
      UnifiedReduced.importedConstraintsDecoderColumns logical = (entry.data.row entry.pc).map (fun n : Nat => (n : F)) := by
    kernel_rfl
  let native := buildLogical before entry built rfl logical active (Setup.tableWith (ROM.wordsRV before)) core clocks query (by change 1 < 512; decide)
  have inactive := inactive_of_query (Setup.tableWith (ROM.wordsRV before)) logical entry core query (by change 1 < 512; decide)
  have equations : ∀ e ∈ Airbender.Compiler.CPUCompleteness.AddSub.source,
      e.eval (Verification.environment logical) = 0 := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  have columns : ∀ i ∈ Construction.CellView.columns,
      logical i = (Construction.CellTokens.view image time 0 (.register 0) (.register 0) 0).bank i := by
    intro i member
    have consistent := Construction.CellRow.register_consistent registers before image (register_consistent before history) register_mem
    exact (Standard.Construction.Nop.register_columns (p := babyBearModulus) before image time consistent i member).trans
      (Construction.CellRow.register_columns image time regs 0 i member).symm
  refine ⟨entry,native,⟨built,rfl,rfl,?_,?_,?_⟩⟩
  · exact (boundary_projection logical).1
  · change (⟨.addSub,project logical⟩ : Row babyBearModulus PooledFamily).finish = _
    rw [(boundary_projection logical).2]
    change (⟨(((before.pc.toNat+4)%65536 : Nat),((before.pc.toNat+4)/65536 : Nat)),clock (time+4)⟩ : PCState.State babyBearModulus) = _
    rw [afterPC]
    have target : (before.pc+4).toNat = before.pc.toNat+4 := by
      simp [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (pc_fits premises)]
    simp only [PCState.boundary,PCState.encode,target,Arithmetic.limbBase]
  · refine ⟨0,.register 0,.register 0,0,before,?_,?_,?_⟩
    · change (⟨.addSub,project logical⟩ : Row babyBearModulus PooledFamily).memorySteps = _
      rw [memory_projection logical active inactive equations]
      change (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
        (readToken logical port,writeToken UnifiedReduced.importedConstraintsTraceColumns logical port)) = _
      exact (Construction.CellView.imported_tokens logical
        (Construction.CellTokens.view image time 0 (.register 0) (.register 0) 0) premises.clock columns).trans
        (tokens before history time 0 (.register 0) (.register 0) 0)
    · simp [Cell.applyRV,Cell.readRV,RV.State.getReg]
    · simpa only [reading,Bool.toNat_false,List.drop_zero,afterPC,RV.State.nextInstr] using agreement

end Airbender.Compiler.CPUCompleteness.AddSub

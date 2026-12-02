module
public import Proven.Compiler.CPUCompleteness.AddSub.Nop
public import Proven.UnifiedReduced.Caller.Construction.Memory

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

private theorem request_projection (logical : Nat → F) :
    Delegation.Requests.caller (project logical) = Caller.request logical := rfl

theorem caller_complete : AddSubCallerCompletenessClaim := by
  intro kind admitted before after time history premises
  let image := initialImage before history
  let logical := Caller.Construction.logical before image time kind
  let data : RVMachineDecoderData := ⟨.pooled .addSub,0,kind.csr.toNat,0,⟨0,0⟩,128,0⟩
  let entry : RVMachineProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,data⟩
  have execution := Construction.FieldAgreement.execution .babyBear before after (.delegate kind) premises.fetched premises.stepped
  have fetch : rvProgramFetchAllowed before.pc := by
    change before.pc.toNat < RV.ROM_END ∧ before.pc.toNat%4 = 0
    exact ⟨by have bound := execution.2.1; change _ ≤ RV.ROM_END at bound; omega,execution.1⟩
  have projected : rvMachineDecoderFields .unrolledFullUnsigned (.delegate kind) = some data := by
    simp [rvMachineDecoderFields,rvMachineExtraFields,admitted,RVMachineConfig.arithmeticFamily,data,Option.orElse]
  have built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry := by
    simp [rvMachineProgramEntryWith,fetch,premises.fetched,projected,entry]
  have holds := Caller.Construction.source_holds_at before image time kind premises.history (pc_fits premises)
    premises.clock premises.capacity
  have core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV before))) :=
    Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have clocks := Verification.holds_of_sublist holds (List.sublist_append_right _ _)
  have query : nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
      UnifiedReduced.importedConstraintsDecoderColumns logical = (entry.data.row entry.pc).map (fun n : Nat => (n : F)) :=
    Caller.Construction.query before image time kind
  let native := buildLogical before entry built rfl logical rfl (Setup.tableWith (ROM.wordsRV before)) core clocks query (by change 128 < 512; decide)
  refine ⟨entry,native,⟨built,rfl,?_,?_,?_,?_,?_⟩⟩
  · rfl
  · exact (request_projection logical).trans (Caller.Construction.request before image time kind premises.clock)
  · exact (boundary_projection logical).1.trans (Caller.Construction.start before image time kind)
  · have target : BitVec.ofNat 32 (before.pc.toNat+4) = before.pc+4 := by apply BitVec.eq_of_toNat_eq; simp
    exact (boundary_projection logical).2.trans ((Caller.Construction.finish before image time kind (pc_fits premises)).trans
      (congrArg (fun pc => PCState.boundary pc (clock (time+4))) target))
  · change (Delegation.Caller.machinePorts (⟨.addSub,project logical⟩ : Row babyBearModulus PooledFamily)).toList.map (fun port =>
      (readToken (project logical) port,writeToken Airbender.AddSub.importedConstraintsTraceColumns (project logical) port)) = _
    have two := Construction.Clock.access_no_carry time 2 premises.clock (by decide)
    simp [Delegation.Caller.machinePorts,Delegation.Requests.Selected,Delegation.Caller.architecturalPorts,
      Airbender.AddSub.importedConstraintsMemoryPorts,Airbender.AddSub.importedConstraintsTraceColumns,
      Airbender.AddSub.importedConstraintsDecoderColumns,readToken,writeToken,MemoryAddress.code,MemoryPort.readCode,MemoryPort.writeCode,WordColumns.code,
      WordColumns.evaluate,pairCode,rawPair,project,targetSymbol,indices,symbol,Expression.eval,Verification.environment,
      logical,Caller.Construction.logical,Caller.Construction.frame,Caller.Construction.parameters,Caller.Construction.previous,
      Caller.Construction.assignment,Modular.FrameConstruction.Frame.apply,Modular.FrameConstruction.Parameters.frame,
      image,initialImage,token,clock,Trace.clock,Trace.timestampBase,wordCode,Cell.addressCode,Construction.Clock.encode,two.1,two.2,Nat.cast_add]

end Airbender.Compiler.CPUCompleteness.AddSub

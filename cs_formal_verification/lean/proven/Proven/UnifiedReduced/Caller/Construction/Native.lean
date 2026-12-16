module
public import Proven.UnifiedReduced.Caller.Construction.Row
public import Proven.Trace.Construction.FieldRowNative

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Trace Trace.Construction Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Construct a caller's physical equations, placements and all exact native
    queries against the genuine public ROM, including its full CSR request. -/
noncomputable def native (before after initial : RV.State) (image : TimedMemory.Image)
    (time : Nat) (kind : RV.DelegationKind) (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (admitted : RVMachineConfig.unified.admitsDelegation kind = true)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate kind))
    (stepped : RV.stepAt RV.ROM_END before = some after)
    (history : TimedMemory.Before image time) (pcFits : before.pc.toNat+4 < 4294967296)
    (aligned : time%4 = 0) (fits : time+4 < 524288*524288)
    (rom : before.rom = initial.rom)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (address : before.pc ∈ addresses) : UnifiedLogicalRowCertificate (NativePublicSetup.rows initial program) := by
  have built : rvMachineProgramEntryWith .unified initial before.pc = some (entry before kind) := by
    rw [← FieldRow.builder_rom .unified before initial before.pc rom]
    exact entry_built before after kind admitted fetched stepped
  have entries : addresses.filterMap (rvMachineProgramEntryWith .unified initial) = program := by
    simpa only [rvMachineProgramImage,Option.some.injEq] using publicImage
  have member : entry before kind ∈ program := by
    rw [← entries]
    exact List.mem_filterMap.mpr ⟨before.pc,address,built⟩
  have actualFetch := Machine.Proofs.machine_entry_fetch publicImage (entry before kind) member
  have words : ROM.wordsRV before = ROM.wordsRV initial := by unfold ROM.wordsRV; rw [rom]
  apply CPUWitnesses.Unified.Completeness.row initial program (logical before image time kind) ?_ ?_ (by rfl)
  · change FlatOperation.ConstraintsHoldFlat (Verification.environment (logical before image time kind))
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV initial)) ++ UnifiedReduced.importedConstraintsTimestampLookups)
    rw [← words]
    exact source_holds_at before image time kind history pcFits aligned fits
  · exact {
      entry := entry before kind
      family := rfl
      bounded := actualFetch.1.1
      slot := ProgramImage.slot publicImage (entry before kind) member
      query := query before image time kind }

theorem native_row (before after initial : RV.State) (image : TimedMemory.Image)
    (time : Nat) (kind : RV.DelegationKind) (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (admitted : RVMachineConfig.unified.admitsDelegation kind = true)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate kind))
    (stepped : RV.stepAt RV.ROM_END before = some after)
    (history : TimedMemory.Before image time) (pcFits : before.pc.toNat+4 < 4294967296)
    (aligned : time%4 = 0) (fits : time+4 < 524288*524288)
    (rom : before.rom = initial.rom)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (address : before.pc ∈ addresses) :
    (native before after initial image time kind addresses program admitted fetched stepped history pcFits aligned fits
      rom publicImage address).row = ⟨.machine,logical before image time kind⟩ := rfl

end Airbender.UnifiedReduced.Caller.Construction

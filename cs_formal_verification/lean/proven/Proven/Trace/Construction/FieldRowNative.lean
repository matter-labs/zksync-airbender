module
public import Proven.Trace.Construction.FieldRow
public import Proven.Compiler.UnifiedRowCompleteness

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem builder_rom (config : RVMachineConfig) (before initial : RV.State) (pc : BitVec 32)
    (same : before.rom = initial.rom) : rvMachineProgramEntryWith config before pc =
      rvMachineProgramEntryWith config initial pc := by
  unfold rvMachineProgramEntryWith
  rw [same]

/-- Finish a constructed BabyBear source frame with every actual native gate,
    placement and uncompressed lookup against the genuine public ROM image. -/
noncomputable def Certificate.native {cells before after image time}
    (cert : Certificate .babyBear cells before after image time) (initial : RV.State)
    (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (rom : before.rom = initial.rom)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (address : before.pc ∈ addresses) : Compiler.UnifiedLogicalRowCertificate (Compiler.NativePublicSetup.rows initial program) := by
  have built : rvMachineProgramEntryWith .unified initial before.pc = some cert.entry := by
    rw [← builder_rom .unified before initial before.pc rom]
    exact cert.built
  have entries : addresses.filterMap (rvMachineProgramEntryWith .unified initial) = program := by
    simpa only [rvMachineProgramImage,Option.some.injEq] using publicImage
  have member : cert.entry ∈ program := by
    rw [← entries]
    exact List.mem_filterMap.mpr ⟨before.pc,address,built⟩
  have fetched := Machine.Proofs.machine_entry_fetch publicImage cert.entry member
  have words : ROM.wordsRV before = ROM.wordsRV initial := by
    unfold ROM.wordsRV
    rw [rom]
  apply Compiler.CPUWitnesses.Unified.Completeness.row initial program cert.assignment ?_ ?_ cert.active
  · change FlatOperation.ConstraintsHoldFlat (Verification.environment cert.assignment)
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV initial)) ++
        UnifiedReduced.importedConstraintsTimestampLookups)
    rw [← words]
    exact cert.satisfies
  · exact {
      entry := cert.entry
      family := cert.family
      bounded := fetched.1.1
      slot := ProgramImage.slot publicImage cert.entry member
      query := cert.query }

theorem Certificate.native_row {cells before after image time}
    (cert : Certificate .babyBear cells before after image time) (initial : RV.State)
    (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (rom : before.rom = initial.rom)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (address : before.pc ∈ addresses) :
    (cert.native initial addresses program rom publicImage address).row = cert.row := rfl

end Airbender.Trace.Construction.FieldRow

module
public import Proven.Trace.Construction.FieldAgreement
public import Proven.Trace.Machine.Program

@[expose] public section
namespace Airbender.Trace.Construction.FieldProgram
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Ordinary preprocessing and the machine projection retain the same metadata.
    Extra modular/CSR/delegation projections are handled by their own builders. -/
theorem machine_fields_of_ordinary (instruction : RV.Instr) (data : DecoderData UnifiedFamily)
    (metadata : UnifiedReduced.rvDecoderFields instruction = some data) :
    rvMachineDecoderFields .unified instruction =
      some (RVMachineDecoderData.ofOrdinary (family := fun _ => .unified) data) := by
  have ordinary (empty : rvMachineExtraFields .unified instruction = none) :
      rvMachineDecoderFields .unified instruction =
        some (RVMachineDecoderData.ofOrdinary (family := fun _ => .unified) data) := by
    simp [rvMachineDecoderFields, empty, metadata]
  cases instruction
  all_goals try (first | exact ordinary rfl | (solve | cases metadata))
  case mop op rd rs1 rs2 =>
    by_cases zero : rd = 0#5
    · simp [UnifiedReduced.rvDecoderFields, UnifiedReduced.rvNopWrite, zero] at metadata
      subst data
      simp [rvMachineDecoderFields, rvMachineExtraFields, zero, RVMachineConfig.arithmeticFamily,
        RVMachineDecoderData.ofOrdinary, rvNopFields]
    · cases op
      all_goals try (solve | simp [UnifiedReduced.rvDecoderFields, UnifiedReduced.rvNopWrite,
        zero, UnifiedReduced.rvWordFields, UnifiedReduced.rvCustomFields,
        JumpBranchSlt.rvDecoderFields, ShiftBinop.rvDecoderFields] at metadata)
      exact ordinary (by simp [rvMachineExtraFields, zero, rvModularMask])

theorem ordinary_no_special (instruction : RV.Instr) (data : DecoderData UnifiedFamily)
    (metadata : UnifiedReduced.rvDecoderFields instruction = some data) : instruction ≠ .delegate .keccak := by
  intro same
  subst instruction
  cases metadata

/-- The nine-field ordinary query is independent of the host field. -/
theorem ordinary_query {p : Nat} [Fact p.Prime] (entry : UnifiedReduced.RVProgramEntry) :
    ((RVMachineDecoderData.ofOrdinary (family := fun _ => .unified) entry.data).row entry.pc).map
      (fun (n : Nat) => (n : ZMod p)) = entry.query := by
  apply Vector.ext
  intro i bound
  interval_cases i <;> simp [RVMachineDecoderData.ofOrdinary, RVMachineDecoderData.row,
    RVProgramEntry.query, Arithmetic.Word.ofBitVec, Arithmetic.limbBase]

theorem shared_query {p : Nat} [Fact p.Prime] (w : Nat → ZMod p) :
    nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
      UnifiedReduced.importedConstraintsDecoderColumns w = UnifiedReduced.decoderQuery w := rfl

/-- A successful fetch and its computed metadata build the public entry. -/
theorem entry_built_metadata (profile : Standard.Profile) (before after : RV.State) (instruction : RV.Instr)
    (data : RVMachineDecoderData)
    (metadata : rvMachineDecoderFields .unified instruction = some data)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    rvMachineProgramEntryWith .unified before before.pc =
      some ⟨before.pc,RV.read before.rom before.pc 4,data⟩ := by
  have execution := FieldAgreement.execution profile before after instruction fetched stepped
  have capacity : profile.romLimbs * 65536 ≤ 4194304 := by cases profile <;> decide
  have guard : rvProgramFetchAllowed before.pc := by
    change before.pc.toNat < 4194304 ∧ before.pc.toNat % 4 = 0
    exact ⟨by omega,execution.1⟩
  unfold rvMachineProgramEntryWith
  rw [ite_eq_right (by simpa only [not_not] using guard)]
  simp only [fetched,metadata,bind,Option.bind,pure]

/-- A fetched ordinary instruction builds its actual public ROM entry. -/
theorem entry_built (profile : Standard.Profile) (before after : RV.State) (instruction : RV.Instr)
    (data : DecoderData UnifiedFamily)
    (metadata : UnifiedReduced.rvDecoderFields instruction = some data)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    rvMachineProgramEntryWith .unified before before.pc =
      some ⟨before.pc,RV.read before.rom before.pc 4,
        RVMachineDecoderData.ofOrdinary (family := fun _ => .unified) data⟩ := by
  have execution := FieldAgreement.execution profile before after instruction fetched stepped
  have capacity : profile.romLimbs * 65536 ≤ 4194304 := by cases profile <;> decide
  have guard : rvProgramFetchAllowed before.pc := by
    change before.pc.toNat < 4194304 ∧ before.pc.toNat % 4 = 0
    exact ⟨by omega,execution.1⟩
  unfold rvMachineProgramEntryWith
  rw [ite_eq_right (by simpa only [not_not] using guard)]
  simp only [fetched, machine_fields_of_ordinary instruction data metadata, bind, Option.bind, pure]

end Airbender.Trace.Construction.FieldProgram

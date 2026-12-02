module
public import Proven.Compiler.CPUCompleteness.AddSub.DecoderCompatibility
public import Proven.Compiler.CPUCompleteness.AddSub.Certificate
public import Proven.Compiler.CPUCompleteness.AddSub.Program
public import Proven.Trace.Construction.FieldRow

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem singleton_image {config : RVMachineConfig} {before : RV.State} {entry : RVMachineProgramEntry}
    (built : rvMachineProgramEntryWith config before before.pc = some entry) :
    rvMachineProgramImage config before [before.pc] = some [entry] := by
  simp [rvMachineProgramImage,built]

theorem frame_metadata {cells : List Cell} {before after : RV.State} {image : Construction.TimedMemory.Image} {time : Nat}
    (cert : Construction.FieldRow.Certificate .babyBear cells before after image time)
    (entry : RVMachineProgramEntry)
    (built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry)
    (family : entry.data.family = .pooled .addSub) :
    (cert.entry.data.row cert.entry.pc = entry.data.row entry.pc) ∧ cert.entry.data.mask < 512 := by
  have left := Machine.Proofs.machine_entry_fetch (singleton_image cert.built) cert.entry (List.mem_singleton_self _)
  have right := Machine.Proofs.machine_entry_fetch (singleton_image built) entry (List.mem_singleton_self _)
  obtain ⟨instruction,decoded,fields⟩ := left.2.2
  obtain ⟨other,decodedOther,fieldsOther⟩ := right.2.2
  have pc := Construction.ProgramImage.entry_pc cert.built
  have pcOther := Construction.ProgramImage.entry_pc built
  rw [left.2.1,pc] at decoded
  rw [right.2.1,pcOther] at decodedOther
  have same : other = instruction := Option.some.inj (decodedOther.symm.trans decoded)
  subst other
  obtain ⟨rows,small⟩ := decoder_rows instruction cert.entry.data entry.data fields fieldsOther family
  exact ⟨by rw [pc,pcOther]; exact rows before.pc,small⟩

theorem inactive_of_query (setup : Table F (fields 10)) (logical : Nat → F) (entry : RVMachineProgramEntry)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (query : nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
      UnifiedReduced.importedConstraintsDecoderColumns logical = (entry.data.row entry.pc).map (fun n : Nat => (n : F)))
    (small : entry.data.mask < 512) : ∀ i, 20 ≤ i → i < 30 → logical i = 0 := by
  have flags := Machine.Proofs.unified_machine_selectors core query (by omega)
  intro i lower upper
  let bit : Fin 19 := ⟨i-11,by omega⟩
  have flag := flags bit
  have index : UnifiedReduced.importedConstraintsDecoderColumns.flags[bit] = i := by
    interval_cases i <;> rfl
  rw [index] at flag
  have bound : entry.data.mask < 2^bit.val := by
    have power : 2^9 ≤ 2^bit.val := Nat.pow_le_pow_right (by decide) (by dsimp [bit]; omega)
    omega
  simpa only [Nat.testBit_eq_false_of_lt bound,Bool.false_eq_true,↓reduceIte] using flag

theorem frame_inactive {cells : List Cell} {before after : RV.State} {image : Construction.TimedMemory.Image} {time : Nat}
    (cert : Construction.FieldRow.Certificate .babyBear cells before after image time)
    (small : cert.entry.data.mask < 512) : ∀ i, 20 ≤ i → i < 30 → cert.assignment i = 0 :=
  inactive_of_query (Setup.tableWith (ROM.wordsRV before)) cert.assignment cert.entry cert.core cert.query small

noncomputable def buildLogical (before : RV.State) (entry : RVMachineProgramEntry)
    (built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry)
    (family : entry.data.family = .pooled .addSub) (logical : Nat → F) (active : logical 4 = 1)
    (setup : Table F (fields 10))
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) UnifiedReduced.importedConstraintsTimestampLookups)
    (query : nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
      UnifiedReduced.importedConstraintsDecoderColumns logical = (entry.data.row entry.pc).map (fun n : Nat => (n : F)))
    (small : entry.data.mask < 512) : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry]) := by
  have inactive := inactive_of_query setup logical entry core query small
  have member := decoder_member before [entry] entry family
    (Machine.Proofs.machine_entry_fetch (singleton_image built) entry (List.mem_singleton_self _)).1.1
    (Construction.ProgramImage.slot (singleton_image built) entry (List.mem_singleton_self _))
  have decoder : ∃ index, CPUWitnesses.AddSub.sourceFields12 (project logical) =
      NativePublicSetup.rows before [entry] (.pooled .addSub) 0 index := by
    obtain ⟨index,member⟩ := member
    refine ⟨index,?_⟩
    rw [decoder_view logical inactive,query]
    exact member
  exact buildNative before [entry] setup logical active inactive core clocks decoder

noncomputable def buildFrame {cells : List Cell} {before after : RV.State} {image : Construction.TimedMemory.Image} {time : Nat}
    (cert : Construction.FieldRow.Certificate .babyBear cells before after image time)
    (entry : RVMachineProgramEntry)
    (built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry)
    (family : entry.data.family = .pooled .addSub) :
    ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry]) := by
  obtain ⟨rows,small⟩ := frame_metadata cert entry built family
  have inactive := frame_inactive cert small
  have core : FlatOperation.ConstraintsHoldFlat (Verification.environment cert.assignment)
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV before))) := cert.core
  have clocks := Verification.holds_of_sublist cert.satisfies (List.sublist_append_right _ _)
  have member := decoder_member before [entry] entry family
    (Machine.Proofs.machine_entry_fetch (singleton_image built) entry (List.mem_singleton_self _)).1.1
    (Construction.ProgramImage.slot (singleton_image built) entry (List.mem_singleton_self _))
  have decoder : ∃ index, CPUWitnesses.AddSub.sourceFields12 (project cert.assignment) =
      NativePublicSetup.rows before [entry] (.pooled .addSub) 0 index := by
    obtain ⟨index,member⟩ := member
    refine ⟨index,?_⟩
    rw [decoder_view cert.assignment inactive,cert.query,rows]
    exact member
  exact buildNative before [entry] (Setup.tableWith (ROM.wordsRV before)) cert.assignment cert.active inactive core clocks decoder

theorem buildFrame_row {cells : List Cell} {before after : RV.State} {image : Construction.TimedMemory.Image} {time : Nat}
    (cert : Construction.FieldRow.Certificate .babyBear cells before after image time)
    (entry : RVMachineProgramEntry)
    (built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry)
    (family : entry.data.family = .pooled .addSub) :
    (buildFrame cert entry built family).row = (⟨.addSub,project cert.assignment⟩ : Row babyBearModulus PooledFamily) := rfl

end Airbender.Compiler.CPUCompleteness.AddSub

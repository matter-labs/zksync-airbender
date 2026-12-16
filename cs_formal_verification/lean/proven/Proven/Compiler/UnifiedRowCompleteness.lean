module
public import Proven.Compiler.UnifiedLookupMembership
public import Proven.Compiler.UnifiedDecoderCompleteness
public import Proven.Compiler.UnifiedDecoderFields
public import Proven.Compiler.UnifiedSourceCompleteness

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Architectural public-program data for the row's decoded instruction. -/
structure DecoderWitness (program : List Trace.RVMachineProgramEntry) (logical : Nat → F) where
  entry : Trace.RVMachineProgramEntry
  family : entry.data.family = .unified
  bounded : entry.pc.toNat < 4194304
  slot : Trace.rvMachineProgramSlot program (entry.pc.toNat / 4) = some entry
  query : Trace.nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
    UnifiedReduced.importedConstraintsDecoderColumns logical =
      (entry.data.row entry.pc).map (fun (n : Nat) => (n : F))

theorem decoder_member (initial : RV.State) (program : List Trace.RVMachineProgramEntry) (logical : Nat → F)
    (decoded : DecoderWitness program logical) :
    ∃ index, sourceFields18 logical = NativePublicSetup.rows initial program .unified 0 index := by
  rw [decoder_fields,decoded.query]
  exact NativePublicSetup.Completeness.unified_decoder initial program decoded.entry
    decoded.family decoded.bounded decoded.slot

/-- All 27 actual native operands, in their captured selector order, have
    constructed public-table witnesses. -/
theorem tuples_member (initial : RV.State) (program : List Trace.RVMachineProgramEntry) (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.clockConstraints (UnifiedReduced.Setup.tableRV initial)))
    (decoded : DecoderWitness program logical) :
    ∀ group value, value ∈ tuples logical group →
      ∃ index, value = NativePublicSetup.rows initial program .unified group index := by
  intro group value member
  fin_cases group
  · change value ∈ [sourceFields18 logical,sourceFields22 logical,sourceFields23 logical,
      sourceFields24 logical,sourceFields25 logical,sourceFields26 logical] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact decoder_member initial program logical decoded
    · exact source_member initial program logical holds ⟨13,by decide⟩
    · exact source_member initial program logical holds ⟨14,by decide⟩
    · exact source_member initial program logical holds ⟨15,by decide⟩
    · exact source_member initial program logical holds ⟨16,by decide⟩
    · exact source_member initial program logical holds ⟨17,by decide⟩
  · change value ∈ [sourceFields0 logical,sourceFields1 logical,sourceFields2 logical,sourceFields3 logical,
      sourceFields4 logical,sourceFields5 logical,sourceFields6 logical,sourceFields7 logical,sourceFields8 logical,
      sourceFields9 logical,sourceFields10 logical,sourceFields19 logical,sourceFields20 logical] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact source_member initial program logical holds ⟨0,by decide⟩
    · exact source_member initial program logical holds ⟨1,by decide⟩
    · exact source_member initial program logical holds ⟨2,by decide⟩
    · exact source_member initial program logical holds ⟨3,by decide⟩
    · exact source_member initial program logical holds ⟨4,by decide⟩
    · exact source_member initial program logical holds ⟨5,by decide⟩
    · exact source_member initial program logical holds ⟨6,by decide⟩
    · exact source_member initial program logical holds ⟨7,by decide⟩
    · exact source_member initial program logical holds ⟨8,by decide⟩
    · exact source_member initial program logical holds ⟨9,by decide⟩
    · exact source_member initial program logical holds ⟨11,by decide⟩
    · exact source_member initial program logical holds ⟨12,by decide⟩
    · exact source_member initial program logical holds ⟨10,by decide⟩
  · change value ∈ [sourceFields11 logical,sourceFields12 logical,sourceFields13 logical,sourceFields14 logical,
      sourceFields15 logical,sourceFields16 logical,sourceFields17 logical,sourceFields21 logical] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact source_member initial program logical holds ⟨18,by decide⟩
    · exact source_member initial program logical holds ⟨19,by decide⟩
    · exact source_member initial program logical holds ⟨20,by decide⟩
    · exact source_member initial program logical holds ⟨21,by decide⟩
    · exact source_member initial program logical holds ⟨22,by decide⟩
    · exact source_member initial program logical holds ⟨23,by decide⟩
    · exact source_member initial program logical holds ⟨24,by decide⟩
    · exact source_member initial program logical holds ⟨25,by decide⟩

/-- Construct exact uncompressed native lookup occurrences and multiplicities
    from a source row and genuine public decoder data. -/
noncomputable def arguments (initial : RV.State) (program : List Trace.RVMachineProgramEntry)
    (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement Captures.Unified.imported.circuit physical logical)
    (active : logical 4 = 1)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.clockConstraints (UnifiedReduced.Setup.tableRV initial)))
    (decoded : DecoderWitness program logical) :
    NativeLookups.Arguments (NativeLookups.circuitFor .unified) (NativeLookups.selectorsFor .unified)
      physical (NativePublicSetup.rows initial program .unified) where
  tuples := tuples logical
  binding group :=
    (CPUWitnesses.requests_of_enabled physical group (operands group) (resolved group)
      (enabled physical logical agreement active group)).trans
      (congrArg Except.ok (fields physical logical agreement group))
  matching group := LookupArgument.of_membership (NativePublicSetup.rows initial program .unified group)
    (tuples logical group) (tuples_member initial program logical holds decoded group)

/-- A complete BabyBear native row certificate is constructed without a
    canonical-check or native-acceptance premise. -/
noncomputable def row (initial : RV.State) (program : List Trace.RVMachineProgramEntry) (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.clockConstraints (UnifiedReduced.Setup.tableRV initial)))
    (decoded : DecoderWitness program logical) (active : logical 4 = 1) :
    UnifiedLogicalRowCertificate (NativePublicSetup.rows initial program) := by
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have extension := NativeExtension.Unified.native_of_equations (UnifiedReduced.Setup.tableRV initial) logical
    (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  let physical := Classical.choose extension
  have facts := Classical.choose_spec extension
  exact {
    row := ⟨.machine,logical⟩
    physical := physical
    arithmetic := facts.1
    placement := facts.2
    lookups := arguments initial program physical logical facts.2 active holds decoded
    active := active }

end Airbender.Compiler.CPUWitnesses.Unified.Completeness

module
public import Proven.Trace.Construction.ProgramImage
public import Proven.Trace.Machine.ExtraShapes
public import Proven.UnifiedReduced.RV.Row
public import Proven.Compiler.SetupMetadata

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedPublicSetup
open UnifiedReduced Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem ordinary_mask_positive {instruction : RV.Instr} {data : DecoderData UnifiedFamily}
    (fields : UnifiedReduced.rvDecoderFields instruction = some data) : 0 < data.mask := by
  rcases Standard.Proofs.RV.rv_fields_cases fields with ⟨_,rfl⟩ | ⟨_,word⟩ | ⟨_,_,j,jump,rfl⟩ |
      ⟨_,_,_,j,binary,rfl⟩ | ⟨_,_,_,_,custom⟩
  · change 0 < 1; decide
  · have masks := (Standard.Proofs.RV.rv_word_fields_bounds word).2.1
    rcases masks with h | h | h | h | h <;> omega
  · have masks := JumpBranchSlt.Proofs.rv_decoder_masks jump
    change 0 < 1024*j.mask
    rcases masks with h | h | h | h | h | h <;> omega
  · have masks := ShiftBinop.Proofs.rv_decoder_operation_tags binary
    change 0 < 32768*j.mask
    rcases masks with ⟨mask,_⟩ | ⟨mask,_⟩ <;> omega
  · have masks := (Standard.Proofs.RV.rv_custom_fields_bounds custom).2.1
    rcases masks with h | h <;> omega

theorem extra_mask_positive {instruction : RV.Instr} {data : RVMachineDecoderData}
    (fields : rvMachineExtraFields .unified instruction = some data) : 0 < data.mask := by
  rcases Machine.Proofs.extra_shapes fields with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ |
      ⟨op,_,_,_,mask,_,selected,rfl⟩
  · norm_num
  · norm_num
  · norm_num
  · cases op <;> simp only [rvModularMask] at selected
    all_goals first | contradiction | (cases selected; norm_num)

/-- The actual unified public projection has a positive bounded mask and retains every field. -/
theorem metadata {instruction : RV.Instr} {data : RVMachineDecoderData}
    (fields : rvMachineDecoderFields .unified instruction = some data) :
    data.family = .unified ∧ 0 < data.mask ∧ data.mask < babyBearModulus := by
  cases extra : rvMachineExtraFields .unified instruction with
  | some native =>
    have same : native = data := by simpa [rvMachineDecoderFields,extra] using fields
    subst data
    have family := Machine.Proofs.extra_family extra
    have bound := Machine.Proofs.extra_mask_bound extra
    refine ⟨?_,extra_mask_positive extra,by unfold babyBearModulus; omega⟩
    simpa [RVMachineConfig.arithmeticFamily] using family
  | none =>
    obtain ⟨ordinary,projected,rfl⟩ : ∃ ordinary, UnifiedReduced.rvDecoderFields instruction = some ordinary ∧
        RVMachineDecoderData.ofOrdinary (family := fun _ => .unified) ordinary = data := by
      simpa [rvMachineDecoderFields,extra] using fields
    have bound := (Standard.Proofs.RV.rv_field_bounds projected).2.1
    exact ⟨rfl,ordinary_mask_positive projected,by change ordinary.mask < babyBearModulus; unfold babyBearModulus; omega⟩

/-- Every entry of the fixed public ROM image has checked native decoder metadata. -/
theorem bound_of_image {initial : RV.State} {addresses : List (BitVec 32)} {program : List RVMachineProgramEntry}
    (image : rvMachineProgramImage .unified initial addresses = some program)
    (capacity : program.length ≤ NativePublicSetup.decoderCapacity) :
    NativePublicSetup.Bound initial program (NativePublicSetup.rows initial program) where
  binding := rfl
  fits := capacity
  mask entry member := by
    obtain ⟨instruction,_,fields⟩ := (Machine.Proofs.machine_entry_fetch image entry member).2.2
    exact Or.inl (metadata fields).2
  omitted entry member index missing := by
    obtain ⟨instruction,_,fields⟩ := (Machine.Proofs.machine_entry_fetch image entry member).2.2
    rw [(metadata fields).1,NativePublicSetup.Metadata.columns_binding] at missing
    fin_cases index <;> norm_num [NativePublicSetup.Metadata.columns,NativePublicSetup.Metadata.hasFunct3] at missing

/-- The visited-image helper is retained for the separate soundness witnesses. -/
theorem bound (initial : RV.State) (visited : List (BitVec 32)) :
    NativePublicSetup.Bound initial (ProgramImage.program initial visited)
      (NativePublicSetup.rows initial (ProgramImage.program initial visited)) :=
  bound_of_image (ProgramImage.image initial visited) (ProgramImage.capacity initial visited)

end Airbender.Trace.Construction.UnifiedPublicSetup

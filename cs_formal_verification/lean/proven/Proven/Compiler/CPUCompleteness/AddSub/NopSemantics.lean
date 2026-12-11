module
public import Human.Compiler.CPUCompleteness
public import Proven.Trace.RVPooled.Arithmetic
public import Proven.Trace.RVPooledRow
public import Proven.Trace.Machine.FieldCases

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

private theorem extra_nop (before : RV.State) (instruction : RV.Instr)
    (fields : rvMachineExtraFields .unrolledFullUnsigned instruction = some nopData) :
    ∃ next, RV.exec before instruction = some next ∧ RV.Same next before.nextInstr := by
  cases instruction <;> simp only [rvMachineExtraFields] at fields
  all_goals try contradiction
  case inputWrite src => exact ⟨_,rfl,RV.Same.refl _⟩
  case inputRead rd =>
    split at fields
    · cases fields
    · rename_i nonzero
      have equal := congrArg (fun data : Option RVMachineDecoderData => data.map (·.rd)) fields
      simp only [Option.map_some,Option.some.injEq,nopData] at equal
      exact False.elim (nonzero (BitVec.eq_of_toNat_eq equal))
  case delegate kind =>
    split at fields
    · have equal := congrArg (fun data : Option RVMachineDecoderData => data.map (·.mask)) fields
      simp [nopData] at equal
    · cases fields
  case mop op rd rs1 rs2 =>
    split at fields
    · rename_i zero
      subst rd
      exact ⟨_,rfl,(Trace.Proofs.rv_same_set_zero before _).nextInstr⟩
    · rename_i nonzero
      cases mask : rvModularMask op with
      | none => simp [mask] at fields
      | some maskValue =>
        have equal := congrArg (fun data : Option RVMachineDecoderData => data.map (·.rd)) fields
        simp only [mask,Option.map_some,Option.some.injEq,nopData] at equal
        exact False.elim (nonzero (BitVec.eq_of_toNat_eq equal))

theorem nop_execution (before : RV.State) (instruction : RV.Instr)
    (fields : rvMachineDecoderFields .unrolledFullUnsigned instruction = some nopData) :
    ∃ next, RV.exec before instruction = some next ∧ RV.Same next before.nextInstr := by
  rcases Machine.Proofs.machine_fields_cases fields with extra | ⟨impossible,_⟩ | ⟨_,ordinary,projected,same⟩
  · exact extra_nop before instruction extra
  · cases impossible
  · have family : ordinary.family = .addSub := by
      have eq := congrArg RVMachineDecoderData.family same
      simpa only [RVMachineDecoderData.ofOrdinary,nopData,RVMachineDecoderFamily.pooled.injEq] using eq.symm
    obtain ⟨data,original,mapped⟩ := (Trace.Proofs.rv_pooled_fields_family projected).1 (Or.inl family)
    have rd : data.rd = 0 := by
      apply BitVec.eq_of_toNat_eq
      change data.rd.toNat = 0
      have eq := congrArg RVMachineDecoderData.rd same
      simpa only [mapped,RVMachineDecoderData.ofOrdinary,DecoderData.mapFamily,nopData,BitVec.toNat_zero] using eq.symm
    have baseFamily : data.family = .addSub := by
      rw [mapped] at family
      cases h : data.family
      · rfl
      · simp only [DecoderData.mapFamily,h,pooledArithmeticFamily] at family
        cases family
    have canonical := Trace.Proofs.rv_decoder_zero_nop original baseFamily rd
    rw [canonical] at original
    exact Trace.Proofs.rv_nop_exec before original

theorem nop_reads_false (instruction : RV.Instr)
    (fields : rvMachineDecoderFields .unrolledFullUnsigned instruction = some nopData) : instruction.readsInput = false := by
  cases instruction <;> try rfl
  rename_i rd
  by_cases zero : rd = 0#5
  · simp [rvMachineDecoderFields,rvMachineExtraFields,rvPooledDecoderFields,rvDecoderFields,
      JumpBranchSlt.rvDecoderFields,MulDiv.rvDecoderFields,ShiftBinop.rvDecoderFields,SubwordMemory.rvDecoderFields,
      zero,Option.orElse] at fields
  · have value := congrArg (fun data : Option RVMachineDecoderData => data.map (·.mask)) fields
    simp [rvMachineDecoderFields,rvMachineExtraFields,zero,Option.orElse,nopData] at value

end Airbender.Compiler.CPUCompleteness.AddSub

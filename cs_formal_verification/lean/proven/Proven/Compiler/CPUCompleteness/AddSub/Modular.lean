module
public import Proven.Compiler.CPUCompleteness.AddSub.Arithmetic
public import Proven.UnifiedReduced.Modular.FrameConstruction.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.CSR.FieldRow

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem modular_fields (op : Airbender.AddSub.Modular.Opcode) (rd rs1 rs2 : RV.Reg) :
    ∃ data, rvMachineDecoderFields .unrolledFullUnsigned (.mop op.rvOp rd rs1 rs2) = some data ∧
      data.family = .pooled .addSub := by
  cases op <;> by_cases zero : rd = 0#5
  all_goals simp [rvMachineDecoderFields,rvMachineExtraFields,Airbender.AddSub.Modular.Opcode.rvOp,
    rvModularMask,RVMachineConfig.arithmeticFamily,zero,Option.orElse]

theorem modular_complete : AddSubModularCompletenessClaim := by
  intro op rd rs1 rs2 before after time history premises
  let cert := Modular.FrameConstruction.buildFieldRow .babyBear registers before after (initialImage before history) time
    op rd rs1 rs2 (register_consistent before history) register_mem registers_aligned
    premises.history (pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  apply complete_of_frame _ before after time history premises cert ?_ (modular_fields op rd rs1 rs2)
  change cert.read = false
  dsimp only [cert]
  unfold Modular.FrameConstruction.buildFieldRow
  split
  · rename_i zero
    subst rd
    rfl
  · rfl

theorem input_complete : AddSubInputCompletenessClaim := by
  intro rd nonzero before after time history premises
  let cert := Standard.Construction.CSR.buildFieldRow .babyBear registers before after (initialImage before history) time
    true rd nonzero (register_consistent before history) register_mem
    premises.history (pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  apply complete_of_frame _ before after time history premises cert rfl
  have nonzeroReg : rd ≠ 0#5 := nonzero
  simp [rvMachineDecoderFields,rvMachineExtraFields,nonzeroReg,RVMachineConfig.arithmeticFamily,Option.orElse]

end Airbender.Compiler.CPUCompleteness.AddSub

module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.RegisterBindings
public import Proven.UnifiedReduced.Standard.Construction.Nop.FieldRow
public import Proven.Trace.Construction.FieldSpecial

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Both hosts construct the same guest BabyBear arithmetic result. -/
noncomputable def buildFieldRow (profile : Standard.Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (op : Opcode) (rd rs1 rs2 : RV.Reg)
    (consistent : CellUpdate.Consistent cells before image)
    (covered : ∀ r, Cell.register r ∈ cells) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp rd rs1 rs2))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    FieldRow.Certificate profile cells before after image time := by
  by_cases zero : rd = 0
  · subst rd
    exact Standard.Construction.Nop.buildFieldRow profile cells before after image time (.mop op.rvOp 0 rs1 rs2)
      consistent covered cellsAligned history pcFits aligned fits fetched (by kernel_rfl) stepped
  let regs := registers rd rs1 rs2
  let previous := RegisterSchedule.previous image time regs
  let s := parameters before time previous rd rs1 rs2
  let w : Nat → ZMod profile.modulus := s.frame.apply
    (Construction.assignment op (before.getReg rs1) (before.getReg rs2) (before.getReg rd))
  let value := outputBits before op rd rs1 rs2
  let target := BitVec.ofNat 32 (before.pc.toNat + 4)
  let data : RVMachineDecoderData := ⟨.unified,rs1.toNat,rs2.toNat,rd.toNat,⟨0,0⟩,Construction.decoderMask op,0⟩
  have nonzero : rd ≠ 0#5 := zero
  have metadata : rvMachineDecoderFields .unified (.mop op.rvOp rd rs1 rs2) = some data := by
    cases op <;> simp [data,rvMachineDecoderFields,rvMachineExtraFields,Opcode.rvOp,nonzero,
      rvModularMask,RVMachineConfig.arithmeticFamily,Construction.decoderMask]
  exact {
    first := rs1
    second := .register rs2
    third := .register rd
    inside := by intro i; fin_cases i <;> exact covered _
    value := value
    target := target
    assignment := w
    zero := by intro equal; exact (zero (Cell.register.inj equal)).elim
    active := by cases op <;> rfl
    columns := by
      intro i member
      exact (register_columns before image time op rd rs1 rs2
        (CellRow.register_consistent cells before image consistent covered) i member).trans
        (CellRow.register_columns image time regs value i member).symm
    start := rfl
    finish := by
      change (⟨(((before.pc.toNat + 4) % 65536 : Nat),((before.pc.toNat + 4) / 65536 : Nat)),
        Clock.encode (time + 4)⟩ : PCState.State profile.modulus) = _
      simp only [target,PCState.boundary,PCState.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pcFits,
        Airbender.Arithmetic.limbBase]
    satisfies := s.source pcFits aligned fits (RegisterSchedule.previous_earlier image time regs history)
      profile op (before.getReg rs1) (before.getReg rs2) (before.getReg rd) (ROM.wordsRV before)
    entry := ⟨before.pc,RV.read before.rom before.pc 4,data⟩
    family := rfl
    built := FieldProgram.entry_built_metadata profile before after _ data metadata fetched stepped
    query := by cases profile <;> cases op <;> kernel_rfl
    read := false
    readFlag := by cases op <;> rfl
    noRequest := by cases op <;> rfl
    noSpecial5 := by
      intro bad
      cases Option.some.inj (fetched.symm.trans bad)
    response := by intro impossible; cases impossible
    agreement := by
      have exec := (FieldAgreement.execution profile before after _ fetched stepped).2.2
      change some (before.setReg rd (RV.mopVal op.rvOp (before.getReg rs1) (before.getReg rs2)
        (before.getReg rd))).nextInstr = some after at exec
      obtain rfl := Option.some.inj exec
      have output : value = RV.mopVal op.rvOp (before.getReg rs1) (before.getReg rs2) (before.getReg rd) :=
        Construction.output_rv op _ _ _
      have next : target = before.pc + 4 := by apply BitVec.eq_of_toNat_eq; simp [target]
      rw [← output]
      change RV.Same {before.setReg rd value with pc := before.pc + 4}
        {CellUpdate.update before (.register rd) value with pc := target,input := before.input}
      rw [← next]
      exact FieldSpecial.controls_same (FieldSpecial.register_update_same before rd value) target before.input }

end Airbender.UnifiedReduced.Modular.FrameConstruction

module
public import Proven.UnifiedReduced.Modular.FrameConstruction.RegisterBindings
public import Proven.UnifiedReduced.Standard.Construction.Nop.RowCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Native modular row construction, with guest BabyBear arithmetic and the
    actual register schedule, including destination-x0 preprocessing. -/
noncomputable def buildRow (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp rd rs1 rs2)) :
    RegisterRow.Certificate before image time := by
  by_cases zero : rd = 0
  · subst rd
    exact Standard.Construction.Nop.buildRow before image time (.mop op.rvOp 0 rs1 rs2)
      consistent history pcFits aligned fits fetched (by kernel_rfl)
  · exact {
      regs := registers rd rs1 rs2
      value := outputBits before op rd rs1 rs2
      target := BitVec.ofNat 32 (before.pc.toNat + 4)
      assignment := logical before time (RegisterSchedule.previous image time (registers rd rs1 rs2)) op rd rs1 rs2
      zero := by intro h; exact (zero h).elim
      active := by cases op <;> rfl
      columns := register_columns before image time op rd rs1 rs2 consistent
      start := rfl
      finish := by
        change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
          Clock.encode (time + 4)⟩ : PCState.State proth120Modulus) = _
        simp only [PCState.boundary, PCState.encode, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt pcFits, Airbender.Arithmetic.limbBase]
      read := by cases op <;> rfl
      native := native_row_exists before time _ op rd rs1 rs2 zero pcFits aligned fits
        (RegisterSchedule.previous_earlier image time _ history) fetched }

end Airbender.UnifiedReduced.Modular.FrameConstruction

module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.RegisterBindings
public import Proven.UnifiedReduced.Standard.Construction.Nop.RowCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Complete native XOR-rotate construction, including destination x0. -/
noncomputable def buildRow (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (kind : Fin 4) (rd rs1 : RV.Reg)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction kind rd rs1)) :
    RegisterRow.Certificate before image time := by
  by_cases zero : rd = 0
  · subst rd
    exact Nop.buildRow before image time (instruction kind 0 rs1) consistent history
      pcFits aligned fits fetched (by fin_cases kind <;> kernel_rfl)
  · exact {
      regs := registers rd rs1
      value := output kind (arguments before rd rs1)
      target := BitVec.ofNat 32 (before.pc.toNat + 4)
      assignment := logical before time (RegisterSchedule.previous image time (registers rd rs1)) kind rd rs1
      zero := by intro h; exact (zero h).elim
      active := rfl
      columns := register_columns before image time kind rd rs1 consistent
      start := rfl
      finish := by
        change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
          Clock.encode (time + 4)⟩ : PCState.State proth120Modulus) = _
        simp only [PCState.boundary, PCState.encode, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt pcFits, Airbender.Arithmetic.limbBase]
      read := rfl
      native := native_row_exists before time _ kind rd rs1 zero pcFits aligned fits
        (RegisterSchedule.previous_earlier image time _ history) fetched }

end Airbender.UnifiedReduced.Standard.Construction.Rotate

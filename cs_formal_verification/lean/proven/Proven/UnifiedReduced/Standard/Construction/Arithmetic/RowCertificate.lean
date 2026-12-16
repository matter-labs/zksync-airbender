module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.RegisterBindings
public import Proven.UnifiedReduced.Standard.Construction.Nop.RowCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct a complete native arithmetic row, with its actual register-port
    schedule, directly from architectural inputs. -/
noncomputable def buildRow (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 immediate)) :
    RegisterRow.Certificate before image time := by
  by_cases zero : rd = 0
  · subst rd
    exact Nop.buildRow before image time (mode.instruction 0 rs1 rs2 immediate) consistent history
      pcFits aligned fits fetched (by cases mode <;> kernel_rfl)
  · exact {
      regs := registers mode rd rs1 rs2
      value := outputBits before mode rd rs1 rs2 immediate
      target := BitVec.ofNat 32 (before.pc.toNat + 4)
      assignment := logical before time (RegisterSchedule.previous image time (registers mode rd rs1 rs2)) mode rd rs1 rs2 immediate
      zero := by intro h; exact (zero h).elim
      active := by cases mode <;> rfl
      columns := register_columns before image time mode rd rs1 rs2 immediate consistent
      start := rfl
      finish := by
        change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
          Clock.encode (time + 4)⟩ : PCState.State proth120Modulus) = _
        simp only [PCState.boundary, PCState.encode, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt pcFits, Airbender.Arithmetic.limbBase]
      read := by cases mode <;> rfl
      native := native_row_exists before time _ mode rd rs1 rs2 immediate zero pcFits aligned fits
        (RegisterSchedule.previous_earlier image time _ history) fetched }

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic

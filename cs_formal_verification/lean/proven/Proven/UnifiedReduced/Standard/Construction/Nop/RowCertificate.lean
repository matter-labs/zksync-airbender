module
public import Proven.UnifiedReduced.Standard.Construction.Nop.RegisterBindings
public import Proven.Trace.Construction.RegisterRow

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct a complete native no-op row directly from architectural inputs. -/
noncomputable def buildRow (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (instruction : RV.Instr)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (fields : Proth120.decoderFields instruction = some rvNopFields) :
    RegisterRow.Certificate before image time where
  regs := fun _ => 0
  value := 0
  target := BitVec.ofNat 32 (before.pc.toNat + 4)
  assignment := logical before time (RegisterSchedule.previous image time (fun _ => 0))
  zero := fun _ => rfl
  active := rfl
  columns := register_columns before image time consistent
  start := rfl
  finish := by
    change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
      Clock.encode (time + 4)⟩ : PCState.State proth120Modulus) = _
    simp only [PCState.boundary, PCState.encode, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt pcFits, Airbender.Arithmetic.limbBase]
  read := by rfl
  native := native_row_exists before time _ instruction pcFits aligned fits
    (RegisterSchedule.previous_earlier image time _ history) fetched fields

end Airbender.UnifiedReduced.Standard.Construction.Nop

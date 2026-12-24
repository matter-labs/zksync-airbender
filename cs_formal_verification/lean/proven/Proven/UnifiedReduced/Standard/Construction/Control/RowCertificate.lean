module
public import Proven.UnifiedReduced.Standard.Construction.Control.Target
public import Proven.UnifiedReduced.Standard.Construction.Control.RegisterBindings
public import Proven.Trace.Construction.RegisterRow

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Construct a native control-flow row from the actual successful instruction.
    The architectural step supplies the target alignment required by the circuit. -/
noncomputable def buildRow (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (after : RV.State) (stepped : Proth120.step before = some after) : RegisterRow.Certificate before image time := by
  let regs := registers mode rd rs1 rs2
  let previous := RegisterSchedule.previous image time regs
  let s := parameters before time previous mode rd rs1 rs2
  let a := arguments before mode rd rs1 rs2 offset
  have alignedTarget := target_aligned before after time previous mode rd rs1 rs2 offset pcFits fetched stepped
  exact {
    regs := regs
    value := output mode (zeroDestination mode rd) s
    target := BitVec.ofNat 32 (cleanTarget mode s a)
    assignment := logical before time previous mode rd rs1 rs2 offset
    zero := by
      intro h
      change mode.destination rd = 0 at h
      simp [output, discarded, zeroDestination, h]
    active := rfl
    columns := register_columns before image time mode rd rs1 rs2 offset consistent
    start := rfl
    finish := by
      change (⟨(((target mode s a % 65536 - target mode s a % 65536 % 4 : Nat) : ZMod proth120Modulus),
        ((target mode s a / 65536 : Nat) : ZMod proth120Modulus)), Clock.encode (time + 4)⟩ : PCState.State proth120Modulus) = _
      have bounds := clean_target_bound mode s a
      have limbs := clean_target_limbs mode s a
      simp only [PCState.boundary, PCState.encode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounds,
        Airbender.Arithmetic.limbBase, limbs.1, limbs.2]
    read := rfl
    native := native_row_exists before time previous mode rd rs1 rs2 offset pcFits aligned fits
      (RegisterSchedule.previous_earlier image time regs history) fetched alignedTarget }

end Airbender.UnifiedReduced.Standard.Construction.Control

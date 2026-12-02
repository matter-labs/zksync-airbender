module
public import Proven.UnifiedReduced.Standard.Construction.Control.Alignment

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The successful architectural step supplies this condition for the
    concrete host's own ROM boundary. -/
theorem exec_of_step_field (profile : Profile) (before after : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    before.pc.toNat % 4 = 0 ∧ RV.exec before (mode.instruction rd rs1 rs2 offset) = some after := by
  unfold RV.stepAt at stepped
  split at stepped
  · rename_i fetchBounds
    refine ⟨fetchBounds.1, ?_⟩
    rw [fetched] at stepped
    cases mode <;> exact stepped
  · cases stepped


/-- The successful architectural step supplies this condition for the
    concrete host's own ROM boundary. -/
theorem target_aligned_field (profile : Profile) (before after : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    target mode (parameters before time previous mode rd rs1 rs2)
      (arguments before mode rd rs1 rs2 offset) % 65536 / 2 % 2 = 0 := by
  obtain ⟨fetch, exec⟩ := exec_of_step_field profile before after mode rd rs1 rs2 offset fetched stepped
  cases mode
  · dsimp only [Mode.instruction, RV.exec, RV.State.jumpAligned] at exec
    split at exec
    · rename_i targetAligned
      rw [BitVec.toNat_add] at targetAligned
      change ((before.pc.toNat + offset.toNat) % 4294967296) % 65536 / 2 % 2 = 0
      omega
    · cases exec
  · dsimp only [Mode.instruction, RV.exec, RV.State.jumpAligned] at exec
    split at exec
    · rename_i targetAligned
      have bit := masked_bit1 (before.getReg rs1 + offset)
      rw [BitVec.toNat_add] at bit
      change (((before.getReg rs1).toNat + offset.toNat) % 4294967296) % 65536 / 2 % 2 = 0
      omega
    · cases exec
  all_goals exact branch_aligned before after time previous _ rd rs1 rs2 offset rfl pcFits fetch exec


end Airbender.UnifiedReduced.Standard.Construction.Control

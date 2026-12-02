module
public import Proven.UnifiedReduced.Standard.Construction.Control.Row
public import Proven.UnifiedReduced.Standard.Construction.Control.Resolution

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem exec_of_step (before after : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (stepped : Proth120.step before = some after) :
    before.pc.toNat % 4 = 0 ∧ RV.exec before (mode.instruction rd rs1 rs2 offset) = some after := by
  unfold Proth120.step RV.stepAt at stepped
  split at stepped
  · rename_i fetchBounds
    refine ⟨fetchBounds.1, ?_⟩
    rw [fetched] at stepped
    cases mode <;> exact stepped
  · cases stepped

theorem branch_instruction (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (branch : mode.family = .branch) :
    mode.instruction rd rs1 rs2 offset = .branch mode.condition rs1 rs2 offset := by
  cases mode <;> first | rfl | cases branch

theorem masked_bit1 (x : BitVec 32) :
    (x &&& ~~~(1 : BitVec 32)).toNat / 2 % 2 = x.toNat / 2 % 2 := by
  have mask : (~~~(1 : BitVec 32)).extractLsb' 1 1 = BitVec.allOnes 1 := by decide +kernel
  have eqn : (x &&& ~~~(1 : BitVec 32)).extractLsb' 1 1 = x.extractLsb' 1 1 := by
    rw [BitVec.extractLsb'_and, mask, BitVec.and_allOnes]
  have value := congrArg BitVec.toNat eqn
  simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.reducePow] using value

theorem branch_aligned (before after : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) (branch : mode.family = .branch)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (fetch : before.pc.toNat % 4 = 0)
    (exec : RV.exec before (mode.instruction rd rs1 rs2 offset) = some after) :
    target mode (parameters before time previous mode rd rs1 rs2)
      (arguments before mode rd rs1 rs2 offset) % 65536 / 2 % 2 = 0 := by
  have result := branch_resolved mode (parameters before time previous mode rd rs1 rs2)
    (arguments before mode rd rs1 rs2 offset) pcFits branch
  have targetEq : target mode (parameters before time previous mode rd rs1 rs2)
      (arguments before mode rd rs1 rs2 offset) =
      (before.pc.toNat + if mode.condition.holds (before.getReg rs1) (before.getReg rs2) then offset.toNat else 4) % 4294967296 := by
    unfold target base increment
    rw [result]
    dsimp only [arguments] at *
    by_cases taken : mode.condition.holds (before.getReg rs1) (before.getReg rs2)
    all_goals simp [branch, taken, parameters, Modular.FrameConstruction.parameters]
  rw [targetEq]
  rw [branch_instruction mode rd rs1 rs2 offset branch] at exec
  dsimp only [RV.exec] at exec
  split at exec
  · unfold RV.State.jumpAligned at exec
    split at exec
    · rename_i taken targetAligned
      rw [BitVec.toNat_add] at targetAligned
      simp only [taken, ↓reduceIte]
      omega
    · cases exec
  · rename_i taken
    simp only [taken, Bool.false_eq_true, ↓reduceIte]
    omega

theorem target_aligned (before after : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (stepped : Proth120.step before = some after) :
    target mode (parameters before time previous mode rd rs1 rs2)
      (arguments before mode rd rs1 rs2 offset) % 65536 / 2 % 2 = 0 := by
  obtain ⟨fetch, exec⟩ := exec_of_step before after mode rd rs1 rs2 offset fetched stepped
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

module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Conditions

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The successful architectural step supplies this condition for the
    concrete host's own ROM boundary. -/
theorem conditions_field (profile : Profile) (before after : RV.State) (store : Bool) (rd rs1 rs2 : RV.Reg) (offset word : BitVec 32)
    (nonzero : store = false → rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction store rd rs1 rs2 offset))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    address (arguments before store rd rs1 rs2 offset word) % 4 = 0 ∧
      (store = true → profile.romLimbs * 65536 ≤ address (arguments before store rd rs1 rs2 offset word)) := by
  unfold RV.stepAt at stepped
  split at stepped
  · rw [fetched] at stepped
    change RV.execAt (profile.romLimbs * 65536) before (instruction store rd rs1 rs2 offset) = some after at stepped
    cases store
    · have nz := nonzero rfl
      simp only [instruction, Bool.false_eq_true, ↓reduceIte] at stepped
      dsimp only [RV.execAt] at stepped
      rw [ite_eq_right nz] at stepped
      split at stepped
      · rename_i valid
        refine ⟨?_, ?_⟩
        · rw [address_arguments]
          exact valid.1
        · intro impossible
          cases impossible
      · cases stepped
    · simp only [instruction, ↓reduceIte] at stepped
      dsimp only [RV.execAt] at stepped
      split at stepped
      · rename_i valid
        refine ⟨?_, ?_⟩
        · rw [address_arguments]
          exact valid.1
        · intro _
          rw [address_arguments]
          exact valid.2.1
      · cases stepped
  · cases stepped


end Airbender.UnifiedReduced.Standard.Construction.Memory

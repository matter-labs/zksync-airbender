module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.State

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem half_load_aligned (before after : RV.State) (signed : Bool) (rd rs1 : RV.Reg) (offset : BitVec 32)
    (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.load 2 signed rd rs1 offset))
    (stepped : RV.stepAt RV.ROM_END before = some after) : (before.getReg rs1+offset).toNat%2 = 0 := by
  unfold RV.stepAt at stepped
  split at stepped
  · rw [fetched] at stepped
    change RV.execAt RV.ROM_END before (.load 2 signed rd rs1 offset) = some after at stepped
    dsimp only [RV.execAt] at stepped
    rw [ite_eq_right nonzero] at stepped
    split at stepped
    · rename_i valid
      exact valid.1
    · cases stepped
  · cases stepped

theorem store_guards (before after : RV.State) (n : Nat) (rs2 rs1 : RV.Reg) (offset : BitVec 32)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.store n rs2 rs1 offset))
    (stepped : RV.stepAt RV.ROM_END before = some after) :
    (before.getReg rs1+offset).toNat%n = 0 ∧ RV.ROM_END ≤ (before.getReg rs1+offset).toNat := by
  unfold RV.stepAt at stepped
  split at stepped
  · rw [fetched] at stepped
    change RV.execAt RV.ROM_END before (.store n rs2 rs1 offset) = some after at stepped
    dsimp only [RV.execAt] at stepped
    split at stepped
    · rename_i valid
      exact ⟨valid.1,valid.2.1⟩
    · cases stepped
  · cases stepped

theorem state_conditions (mode : Mode) (before after : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : mode.store = false → rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (stepped : RV.stepAt RV.ROM_END before = some after) :
    Conditions mode (stateArguments mode before rd rs1 rs2 offset) := by
  cases mode
  · exact ⟨(fun impossible => by cases impossible), (fun impossible => by cases impossible)⟩
  · exact ⟨(fun impossible => by cases impossible), (fun impossible => by cases impossible)⟩
  · have aligned := half_load_aligned before after true rd rs1 offset (nonzero rfl) fetched stepped
    refine ⟨(fun _ => ?_), (fun impossible => by cases impossible)⟩
    change address (stateArguments .lh before rd rs1 rs2 offset)%2 = 0
    rw [state_address]
    exact aligned
  · have aligned := half_load_aligned before after false rd rs1 offset (nonzero rfl) fetched stepped
    refine ⟨(fun _ => ?_), (fun impossible => by cases impossible)⟩
    change address (stateArguments .lhu before rd rs1 rs2 offset)%2 = 0
    rw [state_address]
    exact aligned
  · have guards := store_guards before after 1 rs2 rs1 offset fetched stepped
    refine ⟨(fun impossible => by cases impossible), (fun _ => ?_)⟩
    apply rom_of_writable
    rw [state_address]
    exact guards.2
  · have guards := store_guards before after 2 rs2 rs1 offset fetched stepped
    refine ⟨fun _ => ?_,fun _ => ?_⟩
    · change address (stateArguments .sh before rd rs1 rs2 offset)%2 = 0
      rw [state_address]
      exact guards.1
    · apply rom_of_writable
      rw [state_address]
      exact guards.2

end Airbender.Compiler.CPUCompleteness.SubwordMemory

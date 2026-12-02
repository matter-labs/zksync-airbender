module
public import Proven.Trace.Construction.CellUpdate
public import Proven.ISA.RV.MemSubword
public import Proven.ISA.RV.Same

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Common
open Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Writing a word already read from memory preserves every byte. -/
theorem write_read (memory : RV.Word → BitVec 8) (address : RV.Word) :
    RV.write memory address (RV.read memory address 4) 4 = memory := by
  have merge := RV.write_subword memory address 0 (RV.read memory address 4) 0 0 (by decide)
    (by intro i; simp)
  simpa only [RV.write,BitVec.add_zero] using merge.symm

/-- The cell API may retain the state for an unchanged value. Its result
    agrees with the unconditional architectural write in either case. -/
theorem update_same_write (before : RV.State) (cell : Cell) (value : BitVec 32) :
    RV.Same (Construction.CellUpdate.write before cell value) (Construction.CellUpdate.update before cell value) := by
  unfold Construction.CellUpdate.update
  split
  · rename_i retained
    cases cell with
    | register reg =>
      have read : before.getReg reg = value := Option.some.inj retained
      refine ⟨rfl,fun index => ?_,rfl,rfl,rfl⟩
      change (before.setReg reg value).getReg index = before.getReg index
      by_cases zero : index = 0
      · simp [RV.State.getReg,zero]
      · by_cases same : index = reg
        · subst index
          simp_all [RV.State.getReg,RV.State.setReg]
        · simp [RV.State.getReg,RV.State.setReg,same]
    | ram address =>
      change (if RV.readable address 4 then some (RV.read before.mem address 4) else none) = some value at retained
      split at retained
      · have read := Option.some.inj retained
        refine ⟨rfl,fun _ => rfl,rfl,?_,rfl⟩
        change RV.write before.mem address value 4 = before.mem
        rw [← read,write_read]
      · cases retained
  · exact RV.Same.refl _

end Airbender.Compiler.CPUCompleteness.Common

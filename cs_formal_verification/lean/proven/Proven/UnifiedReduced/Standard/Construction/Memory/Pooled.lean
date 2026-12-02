module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Memory.PooledModel
public import Proven.UnifiedReduced.Standard.Construction.Memory.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem empty_member (profile : Profile) (rom : Nat → BitVec 32) :
    (Bytes.tableFor profile rom).Contains #[] #v[0,0,0,0,0,0,0,0,0,0] := by
  have member := Bytes.fixed_member profile rom 0
  have row : Setup.fixedRow 0 = (#v[0,0,0,0,0,0,0,0,0,0] : Vector Nat 10) := by kernel_rfl
  simpa [row] using member

theorem gate_bit (profile : Profile) (store : Bool) (args : Arguments) :
    gate profile store args = 0 ∨ gate profile store args = 1 := by
  cases store
  · exact rom_bit profile args
  · exact Or.inl rfl

theorem target_member (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (args : Arguments)
    (aligned : address args % 4 = 0) (i : Fin 5) :
    (Bytes.tableFor profile rom).Contains #[] (pooledTarget profile store rom args i) := by
  by_cases zero : i.val = 0
  · rcases gate_bit profile store args with off | on
    · simpa [pooledTarget, zero, off] using empty_member profile rom
    · have load : store = false := by
        cases store
        · rfl
        · simp [gate] at on
      have r : romBit profile args = 1 := by simpa only [gate, load, Bool.false_eq_true, ite_false] using on
      have inside : address args / 65536 < profile.romLimbs := by
        unfold romBit at r
        split at r
        · assumption
        · cases r
      have bound : address args / 4 < profile.romLimbs * 16384 := by omega
      have word : output profile store rom args = rom (address args / 4) := by simp [output, load, r]
      have addr : 4 * (address args / 4) = address args := by omega
      have member := rom_member profile rom (address args / 4) bound
      simpa [pooledTarget, zero, on, word, romRow, Airbender.Arithmetic.Word.ofBitVec,
        Airbender.Arithmetic.limbBase, addr] using member
  · simpa [pooledTarget, zero] using empty_member profile rom

theorem pooled (profile : Profile) (store : Bool) (rom : Nat → BitVec 32)
    (s : Modular.FrameConstruction.Parameters) (args : Arguments) (aligned : address args % 4 = 0) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).Contains
      (Verification.environment (assignment profile store rom s args)) := by
  have same := query profile rom store s args i
  have member := target_member profile store rom args aligned i
  rw [← Vector.toList_map] at same
  unfold Lookup.Contains
  cases profile <;> fin_cases i
  all_goals have vectorEq := Vector.toList_inj.mp same
  all_goals rw [vectorEq]
  all_goals exact member

end Airbender.UnifiedReduced.Standard.Construction.Memory

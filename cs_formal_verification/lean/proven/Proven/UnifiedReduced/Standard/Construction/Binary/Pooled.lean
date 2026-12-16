module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Binary.PooledModel
public import Proven.UnifiedReduced.Standard.Construction.Binary.Tables
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem target_member (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (args : Arguments) (i : Fin 5) :
    (Bytes.tableFor profile rom).Contains #[] (target profile mode args i) := by
  by_cases zero : i.val = 0
  · have same : target profile mode args i =
        (Setup.fixedRow 1).map (fun n : Nat => (n : ZMod profile.modulus)) := by
      simp only [target, zero, ↓reduceDIte]
      cases profile <;> kernel_rfl
    rw [same]
    exact Bytes.fixed_member profile rom 1
  · let j : Fin 4 := ⟨i.val - 1, by have bound := i.isLt; omega⟩
    obtain ⟨index, equality⟩ := fixed_row mode (byte args.first j) (byte args.second j)
    have same : target profile mode args i =
        (Setup.fixedRow index).map (fun n : Nat => (n : ZMod profile.modulus)) := by
      simpa [row, target, zero, resultByte, j] using
        congrArg (Vector.map (fun n : Nat => (n : ZMod profile.modulus))) equality
    rw [same]
    exact Bytes.fixed_member profile rom index

/-- The five actual source queries are all members of their public fixed tables. -/
theorem pooled (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).Contains
      (Verification.environment (assignment profile mode s args)) := by
  have same := query profile rom mode s args i
  have member := target_member profile rom mode args i
  rw [← Vector.toList_map] at same
  unfold Lookup.Contains
  cases profile <;> fin_cases i
  all_goals have vectorEq := Vector.toList_inj.mp same
  all_goals rw [vectorEq]
  all_goals exact member

end Airbender.UnifiedReduced.Standard.Construction.Binary

module
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.PooledModel
public import Proven.UnifiedReduced.Standard.Construction.Binary.Pooled

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem sign_row (args : Arguments) : ∃ i : Fin 1048961,
    (#v[immediateByte args 1, sign args, 0,0,0,0,0,0,0,3] : Vector Nat 10) = Setup.fixedRow i := by
  have small := immediate_byte_bound args 1
  have fixed : 1 + immediateByte args 1 < 524545 := by omega
  have selected : Verification.shiftBinopRow ⟨1 + immediateByte args 1, fixed⟩ =
      (#v[immediateByte args 1, sign args, 0,0,0,0,0,0,0,3] : Vector Nat 10) := by
    dsimp only [Verification.shiftBinopRow]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rfl
  refine ⟨⟨1 + immediateByte args 1, by omega⟩, ?_⟩
  simp only [Setup.fixedRow, dite_eq_left fixed, Setup.binaryRow, selected]
  rfl

theorem target_member (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (args : Arguments) (i : Fin 5) :
    (Bytes.tableFor profile rom).Contains #[] (target profile mode args i) := by
  by_cases zero : i.val = 0
  · obtain ⟨index, equality⟩ := sign_row args
    have same : target profile mode args i =
        (Setup.fixedRow index).map (fun n : Nat => (n : ZMod profile.modulus)) := by
      simpa [target, zero] using congrArg (Vector.map (fun n : Nat => (n : ZMod profile.modulus))) equality
    rw [same]
    exact Bytes.fixed_member profile rom index
  · simpa only [target, zero, ↓reduceIte] using Binary.target_member profile rom mode (helperArguments args) i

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

end Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate

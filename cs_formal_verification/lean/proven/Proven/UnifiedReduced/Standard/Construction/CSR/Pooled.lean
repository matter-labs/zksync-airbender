module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Equations
public import Proven.UnifiedReduced.Standard.Construction.Memory.Pooled

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

attribute [local simp] assignment materialize symbols Expression.eval Verification.environment
  Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate

theorem query (profile : Profile) (rom : Nat → BitVec 32) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile s args))) =
        (#v[0,0,0,0,0,0,0,0,0,0] : Vector (ZMod profile.modulus) 10).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup, Vector.toList]
  all_goals op_index
  all_goals simp

theorem pooled (profile : Profile) (rom : Nat → BitVec 32) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).Contains
      (Verification.environment (assignment profile s args)) := by
  have same := query profile rom s args i
  have member := Memory.empty_member profile rom
  rw [← Vector.toList_map] at same
  unfold Lookup.Contains
  cases profile <;> fin_cases i
  all_goals have vectorEq := Vector.toList_inj.mp same
  all_goals rw [vectorEq]
  all_goals exact member

end Airbender.UnifiedReduced.Standard.Construction.CSR

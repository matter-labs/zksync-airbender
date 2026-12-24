module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.Clocks

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

attribute [local simp] Lookup.Contains Trace.timestampLookup Expression.eval Verification.environment
  assignment materialize symbols Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate Arithmetic.v

theorem clocks (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment profile store rom s args))
      UnifiedReduced.importedConstraintsTimestampLookups := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  refine ⟨?_, ?_⟩
  · intro e member
    cases member
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have old := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp
      (s.clocks_for aligned fits earlier (assignment profile store rom s args))).2
      _ (List.get_mem _ ⟨i, bound⟩)
    have high : i < 8 := bound
    interval_cases i
    all_goals op_index at old ⊢
    all_goals simpa using old

end Airbender.UnifiedReduced.Standard.Construction.Memory

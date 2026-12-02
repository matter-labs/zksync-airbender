module
public import Proven.UnifiedReduced.Standard.Construction.Control.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.Clocks

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

attribute [local simp] Lookup.Contains Trace.timestampLookup Expression.eval Verification.environment
  assignment materialize symbols Comparison.symbols Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate cleanFrame Arithmetic.v

theorem clocks (profile : Profile) (mode : Mode) (zero : Bool) (s : Parameters) (args : Arguments)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment profile mode zero s args))
      UnifiedReduced.importedConstraintsTimestampLookups := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  refine ⟨?_, ?_⟩
  · intro e member
    cases member
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have old := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp
      (s.clocks_for aligned fits earlier (assignment profile mode zero s args))).2
      _ (List.get_mem _ ⟨i, bound⟩)
    have high : i < 8 := bound
    interval_cases i
    all_goals op_index at old ⊢
    all_goals simpa using old

end Airbender.UnifiedReduced.Standard.Construction.Control

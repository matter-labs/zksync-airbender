module
public import Proven.UnifiedReduced.Caller.Construction.Frame
public import Proven.UnifiedReduced.Modular.FrameConstruction.Clocks

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem clocks {p : Nat} [Fact p.Prime] (s : Parameters) (csr : Nat) (aligned : s.time % 4 = 0)
    (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (base : Nat → ZMod p) :
    FlatOperation.ConstraintsHoldFlat
      (Verification.environment ((frame s csr).apply base))
      UnifiedReduced.importedConstraintsTimestampLookups := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  refine ⟨?_, ?_⟩
  · intro e member
    cases member
  · intro lookup member
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
    have bound : i.val < 8 := i.isLt
    have first := Clock.access_bounds (p := p) s aligned fits earlier 0
    have second := Clock.access_bounds (p := p) s aligned fits earlier 1
    have third := Clock.access_bounds (p := p) s aligned fits earlier 2
    have nextLow : (((s.time + 4) % 524288 : Nat) : ZMod p).val < 524288 := by
      simp only [ZMod.val_natCast]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))
    have nextHigh : (((s.time + 4) / 524288 : Nat) : ZMod p).val < 524288 := by
      simp only [ZMod.val_natCast]
      exact lt_of_le_of_lt (Nat.mod_le _ _) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 524288)).mpr fits)
    rcases i with ⟨i, hi⟩
    interval_cases i
    all_goals op_index
    all_goals apply Clock.contains
    all_goals simp only [Expression.eval, Verification.environment, frame, Frame.apply,
      Parameters.frame, Trace.Construction.Clock.encode]
    all_goals norm_num at first second third nextLow nextHigh ⊢
    all_goals ring_nf at first second third nextLow nextHigh ⊢
    all_goals first
      | exact nextLow
      | exact nextHigh
      | exact first.1
      | exact first.2
      | exact second.1
      | exact second.2
      | exact third.1
      | exact third.2

end Airbender.UnifiedReduced.Caller.Construction

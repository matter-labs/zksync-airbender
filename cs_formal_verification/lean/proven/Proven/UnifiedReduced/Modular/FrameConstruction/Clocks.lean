module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Arithmetic
public import Proven.Constraints

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
namespace Clock
open Trace.Construction.Clock

theorem contains {p : Nat} [Fact p.Prime] {entry : Expression (ZMod p)}
    {env : Environment (ZMod p)} (bound : (entry.eval env).val < 524288) :
    (Trace.timestampLookup entry).Contains env := by
  have hc : (Trace.timestampLookup entry).Completeness env :=
    (Lookup.completeness_def_field Trace.timestampTable env entry).mpr bound
  exact (Trace.timestampLookup entry).table.implied_by_completeness _ _ hc

theorem access_equations {p : Nat} (s : Parameters) (aligned : s.time % 4 = 0)
    (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (i : Fin 3) :
    (((s.previous i % 524288 : Nat) : ZMod p) - (s.time % 524288 : Nat) - (i.val : Nat) +
        524288 * (borrow (s.previous i) (s.time + i.val) : Nat) =
      (lowDifference (s.previous i) (s.time + i.val) : ZMod p)) ∧
    (((s.previous i / 524288 : Nat) : ZMod p) - (s.time / 524288 : Nat) + 524288 -
        (borrow (s.previous i) (s.time + i.val) : Nat) =
      (highDifference (s.previous i) (s.time + i.val) : ZMod p)) := by
  have noCarry := access_no_carry s.time i.val aligned (by omega)
  have equalities := comparison_equations (p := p) (s.previous i) (s.time + i.val)
    (earlier i) (by omega)
  rw [noCarry.1, noCarry.2] at equalities
  push_cast at equalities
  constructor
  · linear_combination equalities.1
  · exact equalities.2

theorem access_bounds {p : Nat} (s : Parameters) (aligned : s.time % 4 = 0)
    (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (i : Fin 3) :
    ((((s.previous i % 524288 : Nat) : ZMod p) - (s.time % 524288 : Nat) - (i.val : Nat) +
        524288 * (borrow (s.previous i) (s.time + i.val) : Nat)).val < 524288) ∧
    ((((s.previous i / 524288 : Nat) : ZMod p) - (s.time / 524288 : Nat) + 524288 -
        (borrow (s.previous i) (s.time + i.val) : Nat)).val < 524288) := by
  have eqs := access_equations (p := p) s aligned fits earlier i
  rw [eqs.1, eqs.2]
  have bounds := comparison_bounds (s.previous i) (s.time + i.val) (earlier i) (by omega)
  simp only [ZMod.val_natCast]
  exact ⟨lt_of_le_of_lt (Nat.mod_le _ _) bounds.1, lt_of_le_of_lt (Nat.mod_le _ _) bounds.2⟩

end Clock

theorem Parameters.clocks_for {p : Nat} [Fact p.Prime] (s : Parameters) (aligned : s.time % 4 = 0)
    (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (base : Nat → ZMod p) :
    FlatOperation.ConstraintsHoldFlat
      (Verification.environment (s.frame.apply base))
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
    all_goals simp only [Expression.eval, Verification.environment, Frame.apply,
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

theorem Parameters.clocks {p : Nat} [Fact p.Prime] (s : Parameters) (aligned : s.time % 4 = 0)
    (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (op : Opcode) (a b old : BitVec 32) :
    FlatOperation.ConstraintsHoldFlat
      (Verification.environment (s.frame.apply (Construction.assignment (p := p) op a b old)))
      UnifiedReduced.importedConstraintsTimestampLookups :=
  s.clocks_for aligned fits earlier (Construction.assignment op a b old)

end Airbender.UnifiedReduced.Modular.FrameConstruction

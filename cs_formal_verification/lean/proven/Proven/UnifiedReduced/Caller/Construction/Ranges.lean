module
public import Proven.UnifiedReduced.Caller.Construction.Frame
public import Proven.UnifiedReduced.Modular.FrameConstruction.Ranges

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem base_ranges {p : Nat} [Fact p.Prime] :
    ∀ v ∈ Modular.Construction.rangeColumns, (assignment (p := p) v).val < 65536 := by
  intro v member
  simp only [Modular.Construction.rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [assignment]
  all_goals
    rw [ZMod.val_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le 4 p) (by decide)

private def rangeColumns : Vector Nat 13 := #v[74,75,50,51,1,64,38,39,44,45,80,30,31]
theorem ranges (s : Parameters) (csr : Nat) (csrBound : csr < 65536) (pcFits : s.pc + 4 < 4294967296)
    (setup : Table (ZMod babyBearModulus) (fields 10)) (i : Fin 13) :
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val, show i.val < 18 from by omega⟩).Contains
        (Verification.environment ((frame s csr).apply assignment)) := by
  have bound := s.ranges_for (p := babyBearModulus) pcFits assignment base_ranges (rangeColumns[i])
    (by fin_cases i <;> simp [rangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals first
    | (solve | simpa [Expression.eval,Verification.environment,rangeColumns,frame,Frame.apply,Arithmetic.limbBase] using bound)
    | simpa [Expression.eval,Verification.environment,frame,Frame.apply,ZMod.val_natCast,Arithmetic.limbBase] using
        lt_of_le_of_lt (Nat.mod_le csr babyBearModulus) csrBound

end Airbender.UnifiedReduced.Caller.Construction

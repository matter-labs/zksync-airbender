module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Model
public import Proven.UnifiedReduced.Modular.FrameConstruction.Ranges

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem result_bound (mode : Mode) (pc : Nat) (args : Arguments) : result mode pc args < 4294967296 := by
  simp only [result, subOutput, output]
  split <;> exact Nat.mod_lt _ (by decide)

theorem base_ranges {p : Nat} [Fact p.Prime] (mode : Mode) (pc : Nat) (args : Arguments) :
    ∀ v ∈ Modular.Construction.rangeColumns, (assignment (p := p) mode pc args v).val < 65536 := by
  have low := Nat.mod_lt (result mode pc args) (by decide : 0 < 65536)
  have high : result mode pc args / 65536 < 65536 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)).mpr (result_bound mode pc args)
  intro v member
  simp only [Modular.Construction.rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases mode <;> simp [assignment, Mode.selector, ZMod.val_natCast]
  all_goals first
    | exact lt_of_le_of_lt (Nat.mod_le _ _) low
    | exact lt_of_le_of_lt (Nat.mod_le _ _) high

private def rangeColumns : Vector Nat 13 := #v[74,75,50,51,1,64,38,39,44,45,80,30,31]
private def proth120RangeColumns : Vector Nat 15 := #v[74,75,50,51,57,58,1,64,38,39,44,45,80,30,31]

theorem babyBear_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (mode : Mode) (args : Arguments) (setup : Table (ZMod babyBearModulus) (fields 10)) (i : Fin 13) :
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val, show i.val < 18 from by omega⟩).Contains
        (Verification.environment (s.frame.apply (assignment mode s.pc args))) := by
  have bound := s.ranges_for (p := babyBearModulus) pcFits (assignment mode s.pc args) (base_ranges mode s.pc args) (rangeColumns[i])
    (by fin_cases i <;> simp [rangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, rangeColumns, Arithmetic.limbBase] using bound

theorem proth120_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (mode : Mode) (args : Arguments) (setup : Table (ZMod proth120Modulus) (fields 10)) (i : Fin 15) :
    ((FlatOperation.lookups (Proth120.importedConstraints setup)).get
      ⟨i.val, show i.val < 20 from by omega⟩).Contains
        (Verification.environment (s.frame.apply (assignment mode s.pc args))) := by
  have bound := s.ranges_for (p := proth120Modulus) pcFits (assignment mode s.pc args) (base_ranges mode s.pc args) (proth120RangeColumns[i])
    (by fin_cases i <;> simp [proth120RangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, proth120RangeColumns, Arithmetic.limbBase] using bound

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic

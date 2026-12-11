module
public import Proven.UnifiedReduced.Standard.Construction.Control.Equations
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Frame
public import Proven.UnifiedReduced.Modular.FrameConstruction.Ranges

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem ranges (profile : Profile) (mode : Mode) (zero : Bool) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) :
    ∀ v ∈ Modular.Construction.rangeColumns, (assignment profile mode zero s args v).val < 65536 := by
  have castBound (n : Nat) (bound : n < 65536) : (n : ZMod profile.modulus).val < 65536 := by
    rw [ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) bound
  have differenceSmall := difference_bound mode s args
  have zeroSmall : zeroBit mode s args < 65536 := by have h := zero_bit mode s args; omega
  have signSmall : readFirst mode args / 65536 / 32768 < 65536 := by
    have h := first_bound mode args
    omega
  have cleanSmall : target mode s args % 65536 - target mode s args % 65536 % 4 < 65536 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide))
  have targetSmall := target_bound mode s args
  cases h : discarded mode.family zero
  all_goals intro v member
  all_goals simp only [Modular.Construction.rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact castBound _ (Nat.mod_lt _ (by decide : 0 < 65536))
    | exact castBound _ (by omega : difference mode s args / 65536 < 65536)
    | exact castBound _ zeroSmall
    | exact castBound _ signSmall
    | exact castBound _ (by omega : s.pc / 65536 < 65536)
    | exact castBound _ (lt_trans (s.registers 1).isLt (by decide : 32 < 65536))
    | exact castBound _ (lt_trans (s.registers 2).isLt (by decide : 32 < 65536))
    | exact castBound _ cleanSmall
    | exact castBound _ (by omega : target mode s args / 65536 < 65536)
    | change (0 : ZMod profile.modulus).val < 65536; norm_num
    | solve | simp [assignment, materialize, symbols, Arithmetic.v, Expression.eval,
        Verification.environment, h]
    | simpa [assignment, materialize, symbols, Comparison.symbols, Arithmetic.v, Expression.eval,
        Verification.environment, Modular.FrameConstruction.Frame.apply, raw, h] using castBound (difference mode s args % 65536) (Nat.mod_lt _ (by decide))
    | simpa [assignment, materialize, symbols, Comparison.symbols, Arithmetic.v, Expression.eval,
        Verification.environment, Modular.FrameConstruction.Frame.apply, raw, h] using castBound (difference mode s args / 65536) (by omega)


private def rangeColumns : Vector Nat 13 := #v[74,75,50,51,1,64,38,39,44,45,80,30,31]
private def proth120RangeColumns : Vector Nat 15 := #v[74,75,50,51,57,58,1,64,38,39,44,45,80,30,31]

theorem babyBear_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (mode : Mode) (zero : Bool) (args : Arguments) (setup : Table (ZMod babyBearModulus) (fields 10)) (i : Fin 13) :
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val, show i.val < 18 from by omega⟩).Contains
        (Verification.environment (assignment .babyBear mode zero s args)) := by
  have bound := ranges .babyBear mode zero s args pcFits (rangeColumns[i])
    (by fin_cases i <;> simp [rangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, rangeColumns, Arithmetic.limbBase] using bound

theorem proth120_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (mode : Mode) (zero : Bool) (args : Arguments) (setup : Table (ZMod proth120Modulus) (fields 10)) (i : Fin 15) :
    ((FlatOperation.lookups (Proth120.importedConstraints setup)).get
      ⟨i.val, show i.val < 20 from by omega⟩).Contains
        (Verification.environment (assignment .proth120 mode zero s args)) := by
  have bound := ranges .proth120 mode zero s args pcFits (proth120RangeColumns[i])
    (by fin_cases i <;> simp [proth120RangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, proth120RangeColumns, Arithmetic.limbBase] using bound

end Airbender.UnifiedReduced.Standard.Construction.Control

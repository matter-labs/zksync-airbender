module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.Ranges

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem region_value (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments) :
    assignment profile store rom s args 80 = (regionCode profile args : ZMod profile.modulus) := by
  have eqn := region_field profile args
  dsimp [assignment, materialize, symbols, Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v,
    Expression.eval, Verification.environment, Frame.apply, Modular.FrameConstruction.columns, coordinate, raw]
  norm_num
  linear_combination -eqn

theorem ranges (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) :
    ∀ v ∈ Modular.Construction.rangeColumns, (assignment profile store rom s args v).val < 65536 := by
  have castBound (n : Nat) (bound : n < 65536) : (n : ZMod profile.modulus).val < 65536 := by
    rw [ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) bound
  have addressSmall := address_bound args
  have outputSmall := (output profile store rom args).isLt
  cases store
  all_goals intro v member
  all_goals simp only [Modular.Construction.rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact castBound _ (Nat.mod_lt _ (by decide : 0 < 65536))
    | exact castBound _ (by omega : address args % 65536 / 4 < 65536)
    | exact castBound _ (by omega : address args / 65536 < 65536)
    | exact castBound _ (by omega)
    | change (0 : ZMod profile.modulus).val < 65536; norm_num
    | rw [region_value]; exact castBound _ (region_bound profile args)

private def rangeColumns : Vector Nat 13 := #v[74,75,50,51,1,64,38,39,44,45,80,30,31]
private def proth120RangeColumns : Vector Nat 15 := #v[74,75,50,51,57,58,1,64,38,39,44,45,80,30,31]

theorem babyBear_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (store : Bool) (rom : Nat → BitVec 32) (args : Arguments) (setup : Table (ZMod babyBearModulus) (fields 10)) (i : Fin 13) :
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val, show i.val < 18 from by omega⟩).Contains
        (Verification.environment (assignment .babyBear store rom s args)) := by
  have bound := ranges .babyBear store rom s args pcFits (rangeColumns[i])
    (by fin_cases i <;> simp [rangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, rangeColumns, Arithmetic.limbBase] using bound

theorem proth120_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (store : Bool) (rom : Nat → BitVec 32) (args : Arguments) (setup : Table (ZMod proth120Modulus) (fields 10)) (i : Fin 15) :
    ((FlatOperation.lookups (Proth120.importedConstraints setup)).get
      ⟨i.val, show i.val < 20 from by omega⟩).Contains
        (Verification.environment (assignment .proth120 store rom s args)) := by
  have bound := ranges .proth120 store rom s args pcFits (proth120RangeColumns[i])
    (by fin_cases i <;> simp [proth120RangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, proth120RangeColumns, Arithmetic.limbBase] using bound

end Airbender.UnifiedReduced.Standard.Construction.Memory

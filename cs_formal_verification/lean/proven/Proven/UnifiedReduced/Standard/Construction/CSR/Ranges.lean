module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Equations
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Frame
public import Proven.UnifiedReduced.Modular.FrameConstruction.Ranges

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem base_ranges {p : Nat} [Fact p.Prime] (args : Arguments) :
    ∀ v ∈ Modular.Construction.rangeColumns, (raw (p := p) args v).val < 65536 := by
  have castBound (n : Nat) (bound : n < 65536) : (n : ZMod p).val < 65536 := by
    rw [ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) bound
  have high : args.response.toNat / 65536 < 65536 := by have h := args.response.isLt; omega
  intro v member
  simp only [Modular.Construction.rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact castBound _ (Nat.mod_lt _ (by decide : 0 < 65536))
    | exact castBound _ high
    | norm_num [raw]

theorem range_preserved (profile : Profile) (s : Parameters) (args : Arguments)
    (v : Nat) (member : v ∈ Modular.Construction.rangeColumns) :
    assignment profile s args v = s.frame.apply (raw args) v := by
  simp only [Modular.Construction.rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem ranges (profile : Profile) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) :
    ∀ v ∈ Modular.Construction.rangeColumns, (assignment profile s args v).val < 65536 := by
  intro v member
  rw [range_preserved profile s args v member]
  exact s.ranges_for pcFits (raw args) (base_ranges args) v member

private def rangeColumns : Vector Nat 13 := #v[74,75,50,51,1,64,38,39,44,45,80,30,31]
private def proth120RangeColumns : Vector Nat 15 := #v[74,75,50,51,57,58,1,64,38,39,44,45,80,30,31]

theorem babyBear_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (args : Arguments) (setup : Table (ZMod babyBearModulus) (fields 10)) (i : Fin 13) :
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val, show i.val < 18 from by omega⟩).Contains
        (Verification.environment (assignment .babyBear s args)) := by
  have bound := ranges .babyBear s args pcFits (rangeColumns[i])
    (by fin_cases i <;> simp [rangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, rangeColumns, Arithmetic.limbBase] using bound

theorem proth120_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (args : Arguments) (setup : Table (ZMod proth120Modulus) (fields 10)) (i : Fin 15) :
    ((FlatOperation.lookups (Proth120.importedConstraints setup)).get
      ⟨i.val, show i.val < 20 from by omega⟩).Contains
        (Verification.environment (assignment .proth120 s args)) := by
  have bound := ranges .proth120 s args pcFits (proth120RangeColumns[i])
    (by fin_cases i <;> simp [proth120RangeColumns, Modular.Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, proth120RangeColumns, Arithmetic.limbBase] using bound

end Airbender.UnifiedReduced.Standard.Construction.CSR

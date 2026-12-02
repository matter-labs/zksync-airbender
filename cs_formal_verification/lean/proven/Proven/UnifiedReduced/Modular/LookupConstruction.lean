module
public import Proven.UnifiedReduced.Modular.RowConstructionCommon
public import Proven.WitnessCheck
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.Construction
open AddSub.Modular Verification
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

local notation "B" => (65536 : Nat)
local notation "R" => (4294967296 : Nat)

theorem comparison_bounds (out : Nat) (bound : out < babyBearModulus) :
    out % B + B * borrow out - 1 < B ∧ out / B + 34816 - borrow out < B := by
  have low := Nat.mod_lt out (by decide : 0 < B)
  have split := Nat.mod_add_div out B
  unfold babyBearModulus at bound
  by_cases zero : out % B = 0 <;> simp [borrow, zero] <;> omega

def rangeColumns : List Nat := [74,75,50,51,57,58,1,64,38,39,44,45,80,30,31]

theorem ranges {p : Nat} [Fact p.Prime] (op : Opcode) (a b old : BitVec 32) :
    ∀ v ∈ rangeColumns, (assignment (p := p) op a b old v).val < B := by
  have haLow := Nat.mod_lt a.toNat (by decide : 0 < B)
  have hbLow := Nat.mod_lt b.toNat (by decide : 0 < B)
  have haHigh : a.toNat / B < B :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr a.isLt
  have hbHigh : b.toNat / B < B :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr b.isLt
  have outLow := Nat.mod_lt (output op a b old) (by decide : 0 < B)
  have outSmall : output op a b old < R := lt_trans (output_bound op a b old) (by decide)
  have outHigh : output op a b old / B < B :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr outSmall
  have lowLow := Nat.mod_lt (quotientLow op a b old) (by decide : 0 < B)
  have lowHigh : quotientLow op a b old / B < B :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (quotientLow_bound op a b old)
  have comparison := comparison_bounds _ (output_bound op a b old)
  have comparisonLow := comparison.1
  have comparisonHigh := comparison.2
  have two : 2 < B := by decide
  have three : 3 < B := by decide
  have four : 4 < B := by decide
  intro v member
  simp only [rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases op <;> simp [assignment, Opcode.selector, ZMod.val_natCast, ZMod.val_ofNat]
  all_goals apply lt_of_le_of_lt (Nat.mod_le _ _)
  all_goals assumption

/-- All pooled modular operands are the public zero row. -/
theorem babyBear_pooled (op : Opcode) (a b old : BitVec 32) (words : Nat → BitVec 32) :
    FlatOperation.ConstraintsHoldFlat (environment (assignment op a b old))
      ((UnifiedReduced.importedConstraints (Setup.tableWith (p := babyBearModulus) words)).drop 133) := by
  apply holds_of_checkOps (tables := List.replicate 5 (staticChecked (Setup.tableWith words) rfl))
  · rfl
  · cases op <;> kernel_rfl

theorem proth120_pooled (op : Opcode) (a b old : BitVec 32) (words : Nat → BitVec 32) :
    FlatOperation.ConstraintsHoldFlat (environment (assignment op a b old))
      ((Proth120.importedConstraints (Proth120.tableWith words)).drop 135) := by
  apply holds_of_checkOps (tables := List.replicate 5 (Proth120.Witness.checked words))
  · rfl
  · cases op <;> kernel_rfl

/-- The three predecessor clocks and the successor clock are independent of operand data. -/
theorem clocks (op : Opcode) (a b old : BitVec 32) (p : Nat) [Fact p.Prime]
    (host : p = babyBearModulus ∨ p = proth120Modulus) :
    FlatOperation.ConstraintsHoldFlat (environment (assignment op a b old))
      (UnifiedReduced.importedConstraintsTimestampLookups (p := p)) := by
  apply holds_of_checkOps (tables := List.replicate 8 timestampChecked)
  · rfl
  · rcases host with rfl | rfl <;> cases op <;> kernel_rfl

private def babyBearRangeColumns : Vector Nat 13 := #v[74,75,50,51,1,64,38,39,44,45,80,30,31]
private def proth120RangeColumns : Vector Nat 15 := #v[74,75,50,51,57,58,1,64,38,39,44,45,80,30,31]

theorem babyBear_range (op : Opcode) (a b old : BitVec 32)
    (setup : Table (ZMod babyBearModulus) (fields 10)) (i : Fin 13) :
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val, show i.val < 18 from by omega⟩).Contains (environment (assignment op a b old)) := by
  have bound := ranges (p := babyBearModulus) op a b old (babyBearRangeColumns[i]) (by fin_cases i <;> decide)
  fin_cases i
  all_goals op_index
  all_goals apply range16_contains
  all_goals simpa [Expression.eval, environment, babyBearRangeColumns, Arithmetic.limbBase] using bound

theorem proth120_range (op : Opcode) (a b old : BitVec 32)
    (setup : Table (ZMod proth120Modulus) (fields 10)) (i : Fin 15) :
    ((FlatOperation.lookups (Proth120.importedConstraints setup)).get
      ⟨i.val, show i.val < 20 from by omega⟩).Contains (environment (assignment op a b old)) := by
  have bound := ranges (p := proth120Modulus) op a b old (proth120RangeColumns[i]) (by fin_cases i <;> decide)
  fin_cases i
  all_goals op_index
  all_goals apply range16_contains
  all_goals simpa [Expression.eval, environment, proth120RangeColumns, Arithmetic.limbBase] using bound

theorem babyBear_lookups (op : Opcode) (a b old : BitVec 32) (words : Nat → BitVec 32) :
    ∀ l ∈ FlatOperation.lookups (UnifiedReduced.importedConstraints (Setup.tableWith (p := babyBearModulus) words)),
      l.Contains (environment (assignment op a b old)) := by
  intro l member
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  have bound : i.val < 18 := i.isLt
  by_cases small : i.val < 13
  · exact babyBear_range op a b old _ ⟨i.val, small⟩
  · have pooled := babyBear_pooled op a b old words
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact lookup_of_holds pooled ⟨0, by change 0 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨1, by change 1 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨2, by change 2 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨3, by change 3 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨4, by change 4 < 5; decide⟩

theorem proth120_lookups (op : Opcode) (a b old : BitVec 32) (words : Nat → BitVec 32) :
    ∀ l ∈ FlatOperation.lookups (Proth120.importedConstraints (Proth120.tableWith words)),
      l.Contains (environment (assignment op a b old)) := by
  intro l member
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  have bound : i.val < 20 := i.isLt
  by_cases small : i.val < 15
  · exact proth120_range op a b old _ ⟨i.val, small⟩
  · have pooled := proth120_pooled op a b old words
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact lookup_of_holds pooled ⟨0, by change 0 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨1, by change 1 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨2, by change 2 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨3, by change 3 < 5; decide⟩
    · exact lookup_of_holds pooled ⟨4, by change 4 < 5; decide⟩

end Airbender.UnifiedReduced.Modular.Construction

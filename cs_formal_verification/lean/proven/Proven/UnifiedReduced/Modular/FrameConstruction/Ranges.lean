module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Arithmetic
public import Proven.UnifiedReduced.Modular.LookupConstruction

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem Parameters.ranges_for {p : Nat} [Fact p.Prime] (s : Parameters)
    (pcFits : s.pc + 4 < 4294967296) (base : Nat → ZMod p)
    (bounded : ∀ v ∈ Construction.rangeColumns, (base v).val < 65536) :
    ∀ v ∈ Construction.rangeColumns, (s.frame.apply base v).val < 65536 := by
  have pcHigh : s.pc / 65536 < 65536 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)).mpr (by omega)
  have nextHigh : (s.pc + 4) / 65536 < 65536 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)).mpr pcFits
  have castBound (n : Nat) (bound : n < 65536) : (n : ZMod p).val < 65536 := by
    simp only [ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) bound
  intro v member
  have original := bounded v member
  simp only [Construction.rangeColumns, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact original
    | exact castBound _ pcHigh
    | exact castBound _ nextHigh
    | exact castBound _ (Nat.mod_lt _ (by decide : 0 < 65536))
    | exact castBound _ (lt_trans (s.registers 1).isLt (by decide : 2^5 < 65536))
    | exact castBound _ (lt_trans (s.registers 2).isLt (by decide : 2^5 < 65536))

theorem Parameters.ranges {p : Nat} [Fact p.Prime] (s : Parameters)
    (pcFits : s.pc + 4 < 4294967296) (op : Opcode) (a b old : BitVec 32) :
    ∀ v ∈ Construction.rangeColumns,
      (s.frame.apply (Construction.assignment (p := p) op a b old) v).val < 65536 :=
  s.ranges_for pcFits (Construction.assignment op a b old) (Construction.ranges op a b old)

private def rangeColumns : Vector Nat 13 := #v[74,75,50,51,1,64,38,39,44,45,80,30,31]
private def proth120RangeColumns : Vector Nat 15 := #v[74,75,50,51,57,58,1,64,38,39,44,45,80,30,31]

theorem babyBear_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (op : Opcode) (a b old : BitVec 32)
    (setup : Table (ZMod babyBearModulus) (fields 10)) (i : Fin 13) :
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val, show i.val < 18 from by omega⟩).Contains
        (Verification.environment (s.frame.apply (Construction.assignment op a b old))) := by
  have bound := s.ranges (p := babyBearModulus) pcFits op a b old (rangeColumns[i])
    (by fin_cases i <;> simp [rangeColumns, Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, rangeColumns, Arithmetic.limbBase] using bound

theorem proth120_ranges (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (op : Opcode) (a b old : BitVec 32)
    (setup : Table (ZMod proth120Modulus) (fields 10)) (i : Fin 15) :
    ((FlatOperation.lookups (Proth120.importedConstraints setup)).get
      ⟨i.val, show i.val < 20 from by omega⟩).Contains
        (Verification.environment (s.frame.apply (Construction.assignment op a b old))) := by
  have bound := s.ranges (p := proth120Modulus) pcFits op a b old (proth120RangeColumns[i])
    (by fin_cases i <;> simp [proth120RangeColumns, Construction.rangeColumns])
  fin_cases i
  all_goals op_index
  all_goals apply Verification.range16_contains
  all_goals simpa [Expression.eval, Verification.environment, proth120RangeColumns, Arithmetic.limbBase] using bound

end Airbender.UnifiedReduced.Modular.FrameConstruction

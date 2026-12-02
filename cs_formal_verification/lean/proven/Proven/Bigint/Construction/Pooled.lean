module
public import Proven.Bigint.Construction.PooledModel
public import Proven.Bigint.Construction.Additive

@[expose] public section
namespace Airbender.Bigint.Construction
open Multiplication.Proofs
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

private theorem paired22 (args : Arguments) :
    setupTable.Contains #[] #v[(productCarry args 1 : F),(productCarry args 31 : F),22] := by
  have left := product_carry_bound args (0 : Fin 31)
  have right := product_carry_bound args (30 : Fin 31)
  change productCarry args 1 < 512 at left
  change productCarry args 31 < 512 at right
  exact pair22_member _ _ left right

private theorem paired23 (args : Arguments) :
    setupTable.Contains #[] #v[(productCarry args 2 : F),(productCarry args 30 : F),23] := by
  have left := product_carry_bound args (1 : Fin 31)
  have right := product_carry_bound args (29 : Fin 31)
  change productCarry args 2 < 1024 at left
  change productCarry args 30 < 1024 at right
  exact pair23_member _ _ left right

/-- The complete carry tuples belong to actual fixed rows, with explicit
    capacities for each narrow or wide carry region. -/
theorem target_member (args : Arguments) (i : Fin 29) : setupTable.Contains #[] (target args i) := by
  by_cases zero : i.val = 0
  · have same : i = 0 := Fin.ext zero
    subst i
    exact paired22 args
  by_cases one : i.val = 1
  · have same : i = 1 := Fin.ext one
    subst i
    exact paired23 args
  have tags : 24 ≤ queryTag i ∧ queryTag i ≤ 26 := by
    unfold queryTag
    split_ifs <;> omega
  let kind : Fin 3 := ⟨queryTag i - 24, by omega⟩
  have capacity := product_carry_bound args (firstCarry i)
  rw [first_tag] at capacity
  have exponent : 11 + kind.val = queryTag i - 13 := by dsimp only [kind]; omega
  have bounded : productCarry args ((firstCarry i).val + 1) < 2 ^ (11 + kind.val) := by
    rw [exponent]
    exact capacity
  have member := single_member kind (productCarry args ((firstCarry i).val + 1)) bounded
  have tag : 24 + kind.val = queryTag i := by dsimp only [kind]; omega
  simpa only [target, secondValue, zero, one, ↓reduceIte, Nat.cast_zero, tag] using member

/-- Every imported product-carry query is satisfied. -/
theorem carry_pooled (args : Arguments) (i : Fin 29) :
    ((FlatOperation.lookups (importedConstraints (setupTable (p := babyBearModulus)))).get
      ⟨66 + i.val, by rw [lookup_count]; omega⟩).Contains (Verification.environment (assignment args)) := by
  rw [carry_query_shape]
  unfold Lookup.Contains
  rw [target_value]
  exact target_member args i

/-- Both low-byte banks supply their actual public row witnesses. -/
theorem byte_pooled (args : Arguments) (i : Fin 16) :
    ((FlatOperation.lookups (importedConstraints (setupTable (p := babyBearModulus)))).get
      ⟨34 + i.val, by rw [lookup_count]; omega⟩).Contains (Verification.environment (assignment args)) ∧
    ((FlatOperation.lookups (importedConstraints (setupTable (p := babyBearModulus)))).get
      ⟨50 + i.val, by rw [lookup_count]; omega⟩).Contains (Verification.environment (assignment args)) := by
  rw [(Shapes.low_byte_shape setupTable i).1, (Shapes.low_byte_shape setupTable i).2]
  constructor
  · unfold Lookup.Contains
    have values : (#v[Templates.entry (Shapes.leftColumn i.val), Templates.entry (99+i.val), Templates.tagEntry 41] : Vector (Expression F) 3).map
        (fun e => e.eval (Verification.environment (assignment args))) =
          #v[(left args i : F), ((left args i % 256 : Nat) : F), 41] := by
      simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil,
        Templates.entry_eval, Templates.tag_eval, Nat.cast_ofNat,
        left_value args i, (byte_values args i).1]
    rw [values]
    exact byte_member _ (left_bound args i)
  · unfold Lookup.Contains
    have values : (#v[Templates.entry (39+i.val), Templates.entry (115+i.val), Templates.tagEntry 41] : Vector (Expression F) 3).map
        (fun e => e.eval (Verification.environment (assignment args))) =
          #v[(right args i : F), ((right args i % 256 : Nat) : F), 41] := by
      simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil,
        Templates.entry_eval, Templates.tag_eval, Nat.cast_ofNat,
        right_value args i, (byte_values args i).2]
    rw [values]
    exact byte_member _ (right_bound args i)

end Airbender.Bigint.Construction

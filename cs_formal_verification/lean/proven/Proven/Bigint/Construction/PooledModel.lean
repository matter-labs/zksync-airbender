module
public import Proven.Bigint.Construction.ProductEquations
public import Proven.Bigint.Construction.CarryBounds
public import Proven.Bigint.Construction.Tables

@[expose] public section
namespace Airbender.Bigint.Construction
open Multiplication.Proofs
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

def firstCarry (i : Fin 29) : Fin 31 :=
  ![0,1,2,3,27,28,4,5,6,7,23,24,25,26,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22] i

def queryTag (i : Fin 29) : Nat :=
  if i.val = 0 then 22 else if i.val = 1 then 23 else if i.val < 6 then 24 else if i.val < 14 then 25 else 26

def secondExpression (i : Fin 29) : Expression F :=
  if i.val = 0 then carryEntry 30 else if i.val = 1 then carryEntry 29 else Templates.tagEntry 0

def carryEntries (i : Fin 29) : Vector (Expression F) 3 :=
  #v[carryEntry (firstCarry i).val, secondExpression i, Templates.tagEntry (queryTag i)]

def secondValue (args : Arguments) (i : Fin 29) : Nat :=
  if i.val = 0 then productCarry args 31 else if i.val = 1 then productCarry args 30 else 0

def target (args : Arguments) (i : Fin 29) : Vector F 3 :=
  #v[(productCarry args ((firstCarry i).val + 1) : F), (secondValue args i : F), (queryTag i : F)]

/-- Every carry query is paired with its actual imported expression, including
    both carries in each of the two narrow paired regions. -/
theorem carry_query_shape (i : Fin 29) :
    (FlatOperation.lookups (importedConstraints (setupTable (p := babyBearModulus)))).get
      ⟨66 + i.val, by rw [lookup_count]; omega⟩ = Lookup.mk setupTable.toRaw (carryEntries i) := by
  fin_cases i <;> op_index <;> rfl

theorem carry_entry_value (args : Arguments) (i : Fin 31) :
    (carryEntry i.val : Expression F).eval (Verification.environment (assignment args)) =
      (productCarry args (i.val + 1) : F) := by
  rw [carry_entry_eval]
  exact carry_field args i

private theorem second_value (args : Arguments) (i : Fin 29) :
    (secondExpression i).eval (Verification.environment (assignment args)) = (secondValue args i : F) := by
  unfold secondExpression secondValue
  split
  · exact carry_entry_value args (30 : Fin 31)
  · split
    · exact carry_entry_value args (29 : Fin 31)
    · exact Templates.tag_eval (assignment args) 0

theorem target_value (args : Arguments) (i : Fin 29) :
    (carryEntries i).map (fun e => e.eval (Verification.environment (assignment args))) = target args i := by
  simp only [carryEntries, target, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil,
    carry_entry_value, second_value, Templates.tag_eval]

theorem first_tag (i : Fin 29) : carryTag (firstCarry i) = queryTag i := by
  fin_cases i <;> decide

end Airbender.Bigint.Construction

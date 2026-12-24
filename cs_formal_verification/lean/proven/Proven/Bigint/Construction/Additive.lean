module
public import Proven.Bigint.Construction.Data

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

private theorem bool_bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem left_bound (args : Arguments) (i : Fin 16) : left args i < 65536 := (args.left i).isLt

theorem right_bound (args : Arguments) (i : Fin 16) : right args i < 65536 := (args.right i).isLt

theorem additive_sources (args : Arguments) (i : Fin 16) :
    addLeft args i < 65536 ∧ addRight args i < 65536 := by
  have a := left_bound args i
  have b := right_bound args i
  cases operation : args.operation <;> simp only [addLeft, addRight, operation] <;> omega

theorem additive_carry_boolean (args : Arguments) (i : Nat) : additiveCarry args i ≤ 1 := by
  induction i with
  | zero =>
    unfold additiveCarry incoming
    split
    · exact bool_bound args.carry
    · omega
  | succ n ih =>
    unfold additiveCarry
    split
    · rename_i bound
      have sources := additive_sources args ⟨n,bound⟩
      split
      · split <;> omega
      · omega
    · omega

theorem additive_limb_bound (args : Arguments) (i : Fin 16) : additiveLimb args i < 65536 := by
  unfold additiveLimb
  split <;> exact Nat.mod_lt _ (by decide)

/-- The chosen U16 result and Boolean carry satisfy each actual additive or
    subtraction equation, without assuming any circuit constraint. -/
theorem additive_step (args : Arguments) (i : Fin 16) :
    if subtracting args.operation then
      additiveLimb args i + addRight args i + additiveCarry args i.val =
        addLeft args i + 65536 * additiveCarry args (i.val + 1)
    else addLeft args i + addRight args i + additiveCarry args i.val =
      additiveLimb args i + 65536 * additiveCarry args (i.val + 1) := by
  have sources := additive_sources args i
  have carry := additive_carry_boolean args i.val
  simp only [additiveLimb, additiveCarry, i.isLt, ↓reduceDIte]
  split
  · rename_i subtraction
    change (addLeft args i + 65536 - (addRight args i + additiveCarry args i.val)) % 65536 +
      addRight args i + additiveCarry args i.val = addLeft args i + 65536 *
        (if addLeft args i < addRight args i + additiveCarry args i.val then 1 else 0)
    split
    · rename_i borrow
      have positive : addLeft args i + 65536 - (addRight args i + additiveCarry args i.val) < 65536 := by omega
      rw [Nat.mod_eq_of_lt positive]
      omega
    · rename_i borrow
      have value : addLeft args i + 65536 - (addRight args i + additiveCarry args i.val) =
          (addLeft args i - (addRight args i + additiveCarry args i.val)) + 65536 := by omega
      rw [value, Nat.add_mod_right]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · rename_i subtraction
    exact (Nat.mod_add_div (addLeft args i + addRight args i + additiveCarry args i.val) 65536).symm

end Airbender.Bigint.Construction

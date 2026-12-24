module
public import Proven.Bigint.Construction.Data
public import Proven.KernelRfl
public import Mathlib.Tactic.FinCases
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Bigint.Construction
open Arithmetic
open scoped BigOperators
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Exact number of source-limb pairs in one unshifted diagonal. -/
def diagonalCount (column : Nat) : Nat :=
  if column < 16 then column + 1 else if column < 31 then 31 - column else 0

def pairCount (shift column : Nat) : Nat := if shift ≤ column then diagonalCount (column - shift) else 0

def maximumColumn (column : Nat) : Nat :=
  33357825 * pairCount 0 column + 65025 * pairCount 1 column

def maximumCarry : Nat → Nat
  | 0 => 0
  | n + 1 => (maximumColumn n + maximumCarry n) / 65536

def maximumAccumulator (column : Nat) : Nat := maximumColumn column + maximumCarry column

private theorem count_checked : (List.finRange 32).all (fun i =>
    (List.finRange 2).all (fun shift => decide
      ((∑ j : Fin 16, ∑ k : Fin 16, if j.val + k.val + shift.val = i.val then 1 else 0) =
        pairCount shift.val i.val))) = true := by kernel_rfl

private theorem count_value (i : Fin 32) (shift : Fin 2) :
    (∑ j : Fin 16, ∑ k : Fin 16, if j.val + k.val + shift.val = i.val then 1 else 0) =
      pairCount shift.val i.val :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp count_checked i (List.mem_finRange _))
    shift (List.mem_finRange _))

private theorem diagonal_bound_exact {f : Fin 16 → Fin 16 → Nat} (bound : Nat)
    (small : ∀ j k, f j k ≤ bound) (i : Fin 32) (shift : Fin 2) :
    diagonal f shift.val i.val ≤ bound * pairCount shift.val i.val := by
  unfold diagonal
  rw [← count_value i shift, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  split <;> simp_all

theorem multiplication_column_le (args : Arguments) (i : Fin 32) :
    multiplicationColumn (left args) (right args) i.val ≤ maximumColumn i.val := by
  have bounds (j k : Fin 16) := byte_product_bounds (args.left j).isLt (args.right k).isLt
  have low := diagonal_bound_exact 33357825 (fun j k => (bounds j k).1) i 0
  have high := diagonal_bound_exact 65025 (fun j k => (bounds j k).2) i 1
  exact Nat.add_le_add low high

theorem product_carry_le (args : Arguments) (n : Nat) (bound : n ≤ 32) :
    productCarry args n ≤ maximumCarry n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have columnBound := multiplication_column_le args ⟨n, by omega⟩
    exact Nat.div_le_div_right (Nat.add_le_add columnBound (ih (by omega)))

private theorem maxima_checked : (List.finRange 32).all (fun i => decide
    (maximumAccumulator i.val ≤ 534708224 ∧ maximumCarry i.val < 8192)) = true := by kernel_rfl

theorem product_accumulator_bound (args : Arguments) (i : Fin 32) :
    productAccumulator args i.val ≤ 534708224 := by
  have small := (of_decide_eq_true (List.all_eq_true.mp maxima_checked i (List.mem_finRange _))).1
  exact (Nat.add_le_add (multiplication_column_le args i) (product_carry_le args i.val (by omega))).trans small

theorem product_limb_bound (args : Arguments) (i : Nat) : productLimb args i < 65536 :=
  Nat.mod_lt _ (by decide)

theorem product_last_bound (args : Arguments) : productAccumulator args 31 < 65536 := by
  have col := multiplication_column_le args (31 : Fin 32)
  have carry := product_carry_le args 31 (by decide)
  have last : maximumColumn 31 + maximumCarry 31 = 65535 := by kernel_rfl
  exact lt_of_le_of_lt ((Nat.add_le_add col carry).trans (Nat.le_of_eq last)) (by decide)

end Airbender.Bigint.Construction

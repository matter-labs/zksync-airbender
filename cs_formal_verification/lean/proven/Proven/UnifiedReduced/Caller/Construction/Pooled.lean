module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Caller.Construction.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Standard Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def pooledCheck (rom : Nat → BitVec 32) : Bool :=
  (List.finRange 5).all (fun i => (pooledLookup .babyBear rom i).entry.toList.all (fun e =>
    (CleanExpression.inputs e).all (fun j => decide (j < 137)) &&
      (CleanExpression.inputs (substitute symbols e)).all (fun j => decide (j < 137)) &&
      equal (CleanExpression.polynomial slot (substitute symbols e)) (constant 0)))

theorem pooled_checked (rom : Nat → BitVec 32) : pooledCheck rom = true := by
  kernel_rfl

theorem pooled_zero (rom : Nat → BitVec 32) (i : Fin 5)
    (frame : Frame (ZMod Profile.babyBear.modulus)) (e : Expression (ZMod Profile.babyBear.modulus))
    (member : e ∈ (pooledLookup .babyBear rom i).entry.toList) :
    e.eval (Verification.environment (frame.apply assignment)) = 0 := by
  have allExpressions := List.all_eq_true.mp (pooled_checked rom) i (List.mem_finRange _)
  obtain ⟨bounds, identity⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allExpressions e member)
  obtain ⟨originalScope, newScope⟩ := Bool.and_eq_true_iff.mp bounds
  have equality := equal_sound identity (fun j : Fin 137 => frame.apply assignment j.val)
  rw [polynomial_value _ _ newScope, evaluate_constant,
    interpreted frame _ (fun j hj => of_decide_eq_true
      (List.all_eq_true.mp originalScope j hj))] at equality
  exact equality

theorem pooled (rom : Nat → BitVec 32) (i : Fin 5)
    (frame : Frame (ZMod Profile.babyBear.modulus)) :
    (pooledLookup .babyBear rom i).Contains (Verification.environment (frame.apply assignment)) := by
  unfold Lookup.Contains
  have zero : (pooledLookup .babyBear rom i).entry.map
      (Expression.eval (Verification.environment (frame.apply assignment))) =
      Vector.replicate (pooledLookup .babyBear rom i).table.arity 0 := by
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_map, Vector.getElem_replicate]
    apply pooled_zero rom i frame
    have bound : j < (pooledLookup .babyBear rom i).entry.toList.length := by
      simpa only [Vector.length_toList] using hj
    simpa only [List.get_eq_getElem, Vector.getElem_toList] using
      List.get_mem (pooledLookup .babyBear rom i).entry.toList ⟨j, bound⟩
  rw [zero]
  fin_cases i
  all_goals dsimp only [pooledLookup]
  all_goals op_index
  all_goals exact ⟨0, by kernel_rfl⟩

end Airbender.UnifiedReduced.Caller.Construction

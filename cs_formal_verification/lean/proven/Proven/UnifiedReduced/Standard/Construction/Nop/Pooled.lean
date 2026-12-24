module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Nop.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def pooledCheck (profile : Profile) (rom : Nat → BitVec 32) : Bool :=
  (List.finRange 5).all (fun i => (pooledLookup profile rom i).entry.toList.all (fun e =>
    (CleanExpression.inputs e).all (fun j => decide (j < 137)) &&
      (CleanExpression.inputs (substitute symbols e)).all (fun j => decide (j < 137)) &&
      equal (CleanExpression.polynomial slot (substitute symbols e)) (constant 0)))

theorem pooled_checked (profile : Profile) (rom : Nat → BitVec 32) : pooledCheck profile rom = true := by
  cases profile <;> kernel_rfl

theorem pooled_zero (profile : Profile) (rom : Nat → BitVec 32) (i : Fin 5)
    (frame : Frame (ZMod profile.modulus)) (e : Expression (ZMod profile.modulus))
    (member : e ∈ (pooledLookup profile rom i).entry.toList) :
    e.eval (Verification.environment (frame.apply assignment)) = 0 := by
  have allExpressions := List.all_eq_true.mp (pooled_checked profile rom) i (List.mem_finRange _)
  obtain ⟨bounds, identity⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allExpressions e member)
  obtain ⟨originalScope, newScope⟩ := Bool.and_eq_true_iff.mp bounds
  have equality := equal_sound identity (fun j : Fin 137 => frame.apply assignment j.val)
  rw [polynomial_value _ _ newScope, evaluate_constant,
    interpreted frame _ (fun j hj => of_decide_eq_true
      (List.all_eq_true.mp originalScope j hj))] at equality
  exact equality

theorem pooled (profile : Profile) (rom : Nat → BitVec 32) (i : Fin 5)
    (frame : Frame (ZMod profile.modulus)) :
    (pooledLookup profile rom i).Contains (Verification.environment (frame.apply assignment)) := by
  unfold Lookup.Contains
  have zero : (pooledLookup profile rom i).entry.map
      (Expression.eval (Verification.environment (frame.apply assignment))) =
      Vector.replicate (pooledLookup profile rom i).table.arity 0 := by
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_map, Vector.getElem_replicate]
    apply pooled_zero profile rom i frame
    have bound : j < (pooledLookup profile rom i).entry.toList.length := by
      simpa only [Vector.length_toList] using hj
    simpa only [List.get_eq_getElem, Vector.getElem_toList] using
      List.get_mem (pooledLookup profile rom i).entry.toList ⟨j, bound⟩
  rw [zero]
  cases profile <;> fin_cases i
  all_goals dsimp only [pooledLookup]
  all_goals op_index
  all_goals exact ⟨0, by kernel_rfl⟩

end Airbender.UnifiedReduced.Standard.Construction.Nop

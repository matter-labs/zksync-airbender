module
public import Proven.GKRProtocol.CleanArithmetic

@[expose] public section
namespace Airbender.Compiler.FieldScope
variable {F : Type} [Field F]
set_option warningAsError true

/-- A finite check of every logical input read by an expression. -/
def expressionScope (limit : Nat) (expression : Airbender.Expression F) : Bool :=
  (CleanExpression.inputs expression).all (fun index => decide (index < limit))

def operationScope (limit : Nat) : FlatOperation F → Bool
  | .assert expression => expressionScope limit expression
  | .lookup lookup => lookup.entry.toList.all (expressionScope limit)

theorem eval_congr (expression : Airbender.Expression F) (left right : Environment F)
    (same : ∀ index ∈ CleanExpression.inputs expression, left.get index = right.get index) :
    expression.eval left = expression.eval right := by
  induction expression with
  | var wire => exact same wire.index List.mem_cons_self
  | const _ => rfl
  | add first rest ihFirst ihRest =>
    exact congrArg₂ (· + ·) (ihFirst (fun i h => same i (List.mem_append_left _ h)))
      (ihRest (fun i h => same i (List.mem_append_right _ h)))
  | mul first rest ihFirst ihRest =>
    exact congrArg₂ (· * ·) (ihFirst (fun i h => same i (List.mem_append_left _ h)))
      (ihRest (fun i h => same i (List.mem_append_right _ h)))

theorem expression_transport (expression : Airbender.Expression F) (left right : Environment F)
    (limit : Nat) (scope : expressionScope limit expression = true)
    (same : ∀ index < limit, left.get index = right.get index) :
    expression.eval left = expression.eval right :=
  eval_congr expression left right (fun index member =>
    same index (of_decide_eq_true (List.all_eq_true.mp scope index member)))

theorem lookup_transport (lookup : Lookup F) (left right : Environment F)
    (limit : Nat) (scope : lookup.entry.toList.all (expressionScope limit) = true)
    (same : ∀ index < limit, left.get index = right.get index)
    (data : left.data = right.data) (holds : lookup.Contains left) : lookup.Contains right := by
  have fields : lookup.entry.map left = lookup.entry.map right := by
    apply Vector.ext
    intro index bound
    simp only [Vector.getElem_map]
    apply expression_transport _ left right limit
    · apply List.all_eq_true.mp scope
      simp
    · exact same
  unfold Lookup.Contains at *
  rw [← data, ← fields]
  exact holds

theorem constraints_transport (operations : List (FlatOperation F)) (left right : Environment F)
    (limit : Nat) (scope : operations.all (operationScope limit) = true)
    (same : ∀ index < limit, left.get index = right.get index) (data : left.data = right.data)
    (holds : FlatOperation.ConstraintsHoldFlat left operations) :
    FlatOperation.ConstraintsHoldFlat right operations := by
  induction operations with
  | nil => trivial
  | cons head tail ih =>
    have checks := Bool.and_eq_true_iff.mp scope
    cases head with
    | assert expression =>
      exact ⟨(expression_transport expression left right limit checks.1 same).symm.trans holds.1,
        ih checks.2 holds.2⟩
    | lookup lookup =>
      exact ⟨lookup_transport lookup left right limit checks.1 same data holds.1,
        ih checks.2 holds.2⟩

end Airbender.Compiler.FieldScope

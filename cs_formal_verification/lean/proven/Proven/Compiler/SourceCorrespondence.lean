module
public import Proven.GKRProtocol.CleanArithmetic
public import Proven.KernelRfl
public import Human.Helpers.Properties

@[expose] public section
namespace Airbender.Compiler.SourceCorrespondence
variable {F : Type} [Field F] [DecidableEq F]
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Every source row is paired with a checked structured equation. Both lengths are checked. -/
def sourceChecks {n : Nat} (slot : Nat → Fin n) (rows : List (Airbender.Expression F)) :
    List (Polynomial n F) → List Nat → Bool
  | [], [] => true
  | q :: qs, i :: indices =>
      (rows[i]?.any fun e => equal q (CleanExpression.polynomial slot e)) && sourceChecks slot rows qs indices
  | _, _ => false

/-- Checked source correspondences compose without recomputing their certificates. -/
theorem sourceChecks_append {n : Nat} {slot : Nat → Fin n} {rows : List (Airbender.Expression F)}
    {first rest : List (Polynomial n F)} {left right : List Nat}
    (checkedFirst : sourceChecks slot rows first left = true)
    (checkedRest : sourceChecks slot rows rest right = true) :
    sourceChecks slot rows (first ++ rest) (left ++ right) = true := by
  induction first generalizing left with
  | nil =>
    cases left with
    | nil => exact checkedRest
    | cons i indices => cases checkedFirst
  | cons q qs ih =>
    cases left with
    | nil => cases checkedFirst
    | cons i indices =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checkedFirst
      exact Bool.and_eq_true_iff.mpr ⟨head, ih tail⟩

theorem checked_source {rows : List (Airbender.Expression F)}
    {n : Nat} {polynomials : List (Polynomial n F)} {indices : List Nat}
    {slot : Nat → Fin n}
    (checked : sourceChecks slot rows polynomials indices = true)
    (logical : Nat → F) (values : Fin n → F)
    (agreement : ∀ e ∈ rows, ∀ i ∈ CleanExpression.inputs e, values (slot i) = logical i)
    (holds : ∀ e ∈ rows, e.eval (Verification.environment logical) = 0) :
    Satisfies polynomials values := by
  induction polynomials generalizing indices with
  | nil => intro q member; cases member
  | cons q qs ih =>
    cases indices with
    | nil => cases checked
    | cons i indices =>
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp checked
      intro polynomial member
      rcases List.mem_cons.mp member with rfl | member
      · cases found : rows[i]? with
        | none => simp [found] at first
        | some e =>
          have identity : equal polynomial (CleanExpression.polynomial slot e) = true := by simpa [found] using first
          have present := List.mem_of_getElem? found
          exact (equal_sound identity values).trans
            ((CleanExpression.polynomial_value e slot values
              (Verification.environment logical) (fun j hj => agreement e present j hj)).trans
              (holds e present))
      · exact ih rest polynomial member


end Airbender.Compiler.SourceCorrespondence

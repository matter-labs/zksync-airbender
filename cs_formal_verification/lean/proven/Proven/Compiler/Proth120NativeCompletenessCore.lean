module
public import Proven.Compiler.Proth120Native

@[expose] public section
namespace Airbender.Compiler.Proth120Native

set_option warningAsError true
variable {F : Type} [Field F]

/-- A zero sparse residual also supplies the native gate equation. -/
theorem Gate.holds_of_zero {c : Coordinates n} {g : Gate} {decode : Nat → F}
    {physical : GKRAddress → F}
    (back : ∀ a ∈ g.addresses, c.address (c.wire a) = a)
    (zero : evaluate (physical ∘ c.address) (g.polynomial c decode) = 0) :
    g.Holds decode physical := by
  have input := terms_value (c := c) (decode := decode) (physical := physical) (terms := g.2)
    (fun a ha => back a (List.mem_append_right _ ha))
  cases output : g.1 with
  | none =>
    simp only [Gate.polynomial, output] at zero
    have h := input.symm.trans zero
    simpa [Gate.Holds, output] using h.symm
  | some a =>
    have address := back a (List.mem_append_left _ (by simp [output]))
    simp only [Gate.polynomial, output, evaluate_add, evaluate_atom, evaluate_negate, input,
      Function.comp_apply, address] at zero
    simpa [Gate.Holds, output] using (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using zero))

variable [DecidableEq F]

/-- A checked polynomial identity works in both directions; no native acceptance is assumed. -/
theorem checked_gate {coords : Coordinates n} {decode : Nat → F} {places : List (Nat × GKRAddress)}
    {e : Airbender.Expression F} {g : Gate} (checked : checks coords decode places e g = true)
    {physical : GKRAddress → F} {logical : Nat → F}
    (agreement : ∀ kv ∈ places, logical kv.1 = physical kv.2)
    (zero : e.eval (Verification.environment logical) = 0) : g.Holds decode physical := by
  obtain ⟨⟨ga, la⟩, eq⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
  apply g.holds_of_zero (fun a ha => of_decide_eq_true (List.all_eq_true.mp ga a ha))
  exact ((equal_sound eq _).symm.trans
    (CleanExpression.polynomial_value e coords.slot (physical ∘ coords.address) _ (by
      intro i hi
      exact (agreement _ (of_decide_eq_true (List.all_eq_true.mp la i hi))).symm))).trans zero

/-- Every gate selected by the checked source rows has its native equation. -/
theorem checked_gate_at {c : Coordinates n} {decode : Nat → F}
    {places : List (Nat × GKRAddress)} {rows : List (Airbender.Expression F)}
    {nativeGates : List Gate} {indices : List Nat}
    (checked : checkRows c decode places nativeGates rows indices = true)
    {physical : GKRAddress → F} {logical : Nat → F}
    (agreement : ∀ kv ∈ places, logical kv.1 = physical kv.2)
    (holds : ∀ e ∈ rows, e.eval (Verification.environment logical) = 0) :
    ∀ i ∈ indices, ∀ g, nativeGates[i]? = some g → g.Holds decode physical := by
  induction rows generalizing indices with
  | nil => cases indices <;> simp_all [checkRows]
  | cons e rest ih =>
    cases indices with
    | nil => cases checked
    | cons j indices =>
      obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp checked
      intro i member g found
      rcases List.mem_cons.mp member with rfl | member
      · exact checked_gate (by simpa [found] using first) agreement (holds e List.mem_cons_self)
      · exact ih others (fun e he => holds e (List.mem_cons_of_mem _ he)) i member g found

/-- The checked source-to-native identities are also complete when every native gate is selected. -/
theorem native_rows_complete {c : Coordinates n} {decode : Nat → F}
    {places : List (Nat × GKRAddress)} {rows : List (Airbender.Expression F)}
    {nativeGates : List Gate} {indices : List Nat}
    (checked : checkRows c decode places nativeGates rows indices = true)
    (covered : ∀ i ∈ List.range nativeGates.length, i ∈ indices)
    {physical : GKRAddress → F} {logical : Nat → F}
    (agreement : ∀ kv ∈ places, logical kv.1 = physical kv.2)
    (holds : ∀ e ∈ rows, e.eval (Verification.environment logical) = 0) :
    ∀ g ∈ nativeGates, g.Holds decode physical := by
  intro g member
  obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp member
  exact checked_gate_at checked agreement holds i (covered i (List.mem_range.mpr bound)) _
    (List.getElem?_eq_getElem bound)

end Airbender.Compiler.Proth120Native


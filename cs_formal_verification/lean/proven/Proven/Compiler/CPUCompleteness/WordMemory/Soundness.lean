module
public import Proven.Compiler.CPUCompleteness.WordMemory.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

abbrev substitute (bank : Nat → Airbender.Expression F) (e : Airbender.Expression F) : Airbender.Expression F :=
  UnifiedReduced.Modular.FrameConstruction.substitute bank e

theorem symbol_eval (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 10 ≤ i → i < 28 → logical i = 0)
    (partition : logical 28 = 1-logical 29) (i : Nat) :
    (symbol i).eval (Verification.environment logical) = logical i := by
  unfold symbol
  split_ifs with four off load
  · subst i
    exact active.symm
  · exact (inactive i off.1 off.2).symm
  · subst i
    simpa only [Airbender.Expression.eval,Verification.environment,neg_one_mul,sub_eq_add_neg] using partition.symm
  · rfl

theorem source_eval (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 10 ≤ i → i < 28 → logical i = 0)
    (partition : logical 28 = 1-logical 29) (e : Airbender.Expression F) :
    (substitute symbol e).eval (Verification.environment logical) = e.eval (Verification.environment logical) := by
  induction e with
  | var wire => exact symbol_eval logical active inactive partition wire.index
  | const _ => rfl
  | add left right lh rh => exact congrArg₂ (·+·) lh rh
  | mul left right lh rh => exact congrArg₂ (·*·) lh rh

theorem target_eval (logical : Nat → F) (e : Airbender.Expression F) :
    (substitute targetSymbol e).eval (Verification.environment logical) = e.eval (Verification.environment (project logical)) := by
  rw [UnifiedReduced.Modular.FrameConstruction.substitute_eval]
  rfl

theorem source_scope : source.all (fun e => (CleanExpression.inputs (substitute symbol e)).all
    (fun i => decide (i < 137))) = true := by kernel_rfl

theorem target_scope : targets.all (fun e => (CleanExpression.inputs (substitute targetSymbol e)).all
    (fun i => decide (i < 137))) = true := by kernel_rfl

theorem finite_same (logical : Nat → F) (e : Airbender.Expression F)
    (scope : ∀ i ∈ CleanExpression.inputs e, i < 137) :
    ∀ i ∈ CleanExpression.inputs e,
      (fun index : Fin 137 => logical index.val) (Fin.ofNat 137 i) = (Verification.environment logical).get i := by
  intro i inside
  change logical (i%137) = logical i
  rw [Nat.mod_eq_of_lt (scope i inside)]

theorem source_satisfied (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 10 ≤ i → i < 28 → logical i = 0)
    (partition : logical 28 = 1-logical 29)
    (holds : ∀ e ∈ source, e.eval (Verification.environment logical) = 0) :
    Satisfies relations (fun index : Fin 137 => logical index.val) := by
  intro q member
  obtain ⟨e,present,rfl⟩ := List.mem_map.mp member
  have scope : ∀ i ∈ CleanExpression.inputs (substitute symbol e), i < 137 := by
    intro i inside
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp source_scope e present) i inside)
  rw [CleanExpression.polynomial_value _ _ _ _ (finite_same logical _ scope),source_eval logical active inactive partition]
  exact holds e present

theorem target_zero (logical : Nat → F)
    (holds : Satisfies relations (fun index : Fin 137 => logical index.val))
    (i : Fin 27) (certificate : Combination relations)
    (checked : equal (CleanExpression.polynomial (Fin.ofNat 137)
      (substitute targetSymbol (targets[i.val]'(by change i.val < 27; exact i.isLt))))
      (combination relations certificate) = true) :
    (targets[i.val]'(by change i.val < 27; exact i.isLt)).eval (Verification.environment (project logical)) = 0 := by
  have present : targets[i.val]'(by change i.val < 27; exact i.isLt) ∈ targets := List.getElem_mem _
  have scope : ∀ j ∈ CleanExpression.inputs (substitute targetSymbol targets[i.val]), j < 137 := by
    intro j inside
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp target_scope _ present) j inside)
  have zero := CleanExpression.of_combination (substitute targetSymbol targets[i.val]) (Fin.ofNat 137)
    relations certificate checked (fun index : Fin 137 => logical index.val) holds
    (Verification.environment logical) (finite_same logical _ scope)
  exact (target_eval logical targets[i.val]).symm.trans zero

theorem equations (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 10 ≤ i → i < 28 → logical i = 0)
    (partition : logical 28 = 1-logical 29)
    (holds : ∀ e ∈ source, e.eval (Verification.environment logical) = 0) :
    ∀ e ∈ targets, e.eval (Verification.environment (project logical)) = 0 := by
  have accepted := source_satisfied logical active inactive partition holds
  intro e present
  obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp present
  change i < 27 at bound
  interval_cases i
  · exact target_zero logical accepted ⟨0,by decide⟩ combination0 checked0
  · exact target_zero logical accepted ⟨1,by decide⟩ combination1 checked1
  · exact target_zero logical accepted ⟨2,by decide⟩ combination2 checked2
  · exact target_zero logical accepted ⟨3,by decide⟩ combination3 checked3
  · exact target_zero logical accepted ⟨4,by decide⟩ combination4 checked4
  · exact target_zero logical accepted ⟨5,by decide⟩ combination5 checked5
  · exact target_zero logical accepted ⟨6,by decide⟩ combination6 checked6
  · exact target_zero logical accepted ⟨7,by decide⟩ combination7 checked7
  · exact target_zero logical accepted ⟨8,by decide⟩ combination8 checked8
  · exact target_zero logical accepted ⟨9,by decide⟩ combination9 checked9
  · exact target_zero logical accepted ⟨10,by decide⟩ combination10 checked10
  · exact target_zero logical accepted ⟨11,by decide⟩ combination11 checked11
  · exact target_zero logical accepted ⟨12,by decide⟩ combination12 checked12
  · exact target_zero logical accepted ⟨13,by decide⟩ combination13 checked13
  · exact target_zero logical accepted ⟨14,by decide⟩ combination14 checked14
  · exact target_zero logical accepted ⟨15,by decide⟩ combination15 checked15
  · exact target_zero logical accepted ⟨16,by decide⟩ combination16 checked16
  · exact target_zero logical accepted ⟨17,by decide⟩ combination17 checked17
  · exact target_zero logical accepted ⟨18,by decide⟩ combination18 checked18
  · exact target_zero logical accepted ⟨19,by decide⟩ combination19 checked19
  · exact target_zero logical accepted ⟨20,by decide⟩ combination20 checked20
  · exact target_zero logical accepted ⟨21,by decide⟩ combination21 checked21
  · exact target_zero logical accepted ⟨22,by decide⟩ combination22 checked22
  · exact target_zero logical accepted ⟨23,by decide⟩ combination23 checked23
  · exact target_zero logical accepted ⟨24,by decide⟩ combination24 checked24
  · exact target_zero logical accepted ⟨25,by decide⟩ combination25 checked25
  · exact target_zero logical accepted ⟨26,by decide⟩ combination26 checked26

end Airbender.Compiler.CPUCompleteness.WordMemory

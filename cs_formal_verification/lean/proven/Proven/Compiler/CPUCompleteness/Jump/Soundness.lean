module
public import Proven.Compiler.CPUCompleteness.Jump.Jal
public import Proven.Compiler.CPUCompleteness.Jump.Jalr
public import Proven.Compiler.CPUCompleteness.Jump.Slt
public import Proven.Compiler.CPUCompleteness.Jump.Branch

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

abbrev substitute (bank : Nat → Airbender.Expression F) (e : Airbender.Expression F) : Airbender.Expression F :=
  UnifiedReduced.Modular.FrameConstruction.substitute bank e

theorem source_eval (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical) (e : Airbender.Expression F) :
    (substitute (symbol mode) e).eval (Verification.environment logical) = e.eval (Verification.environment logical) := by
  induction e with
  | var wire => exact compatible wire.index
  | const _ => rfl
  | add left right lh rh => exact congrArg₂ (·+·) lh rh
  | mul left right lh rh => exact congrArg₂ (·*·) lh rh

theorem target_eval (mode : Mode) (logical : Nat → F) (e : Airbender.Expression F) :
    (substitute (targetSymbol mode) e).eval (Verification.environment logical) =
      e.eval (Verification.environment (project mode logical)) := by
  rw [UnifiedReduced.Modular.FrameConstruction.substitute_eval]
  rfl

theorem source_scope (mode : Mode) : source.all (fun e => (CleanExpression.inputs (substitute (symbol mode) e)).all
    (fun i => decide (i < 137))) = true := by cases mode <;> kernel_rfl

theorem target_scope (mode : Mode) : targets.all (fun e => (CleanExpression.inputs (substitute (targetSymbol mode) e)).all
    (fun i => decide (i < 137))) = true := by cases mode <;> kernel_rfl

theorem finite_same (logical : Nat → F) (e : Airbender.Expression F)
    (scope : ∀ i ∈ CleanExpression.inputs e, i < 137) :
    ∀ i ∈ CleanExpression.inputs e,
      (fun index : Fin 137 => logical index.val) (Fin.ofNat 137 i) = (Verification.environment logical).get i := by
  intro i inside
  change logical (i%137) = logical i
  rw [Nat.mod_eq_of_lt (scope i inside)]

theorem source_satisfied (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (holds : ∀ e ∈ source, e.eval (Verification.environment logical) = 0) :
    Satisfies (relations mode) (fun index : Fin 137 => logical index.val) := by
  intro q member
  obtain ⟨e,present,rfl⟩ := List.mem_map.mp member
  have scope : ∀ i ∈ CleanExpression.inputs (substitute (symbol mode) e), i < 137 := by
    intro i inside
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (source_scope mode) e present) i inside)
  rw [CleanExpression.polynomial_value _ _ _ _ (finite_same logical _ scope),source_eval mode logical compatible]
  exact holds e present

theorem target_zero (mode : Mode) (logical : Nat → F)
    (holds : Satisfies (relations mode) (fun index : Fin 137 => logical index.val))
    (i : Fin 26) (certificate : Combination (relations mode))
    (checked : equal (CleanExpression.polynomial (Fin.ofNat 137)
      (substitute (targetSymbol mode) (targets[i.val]'(by change i.val < 26; exact i.isLt))))
      (combination (relations mode) certificate) = true) :
    (targets[i.val]'(by change i.val < 26; exact i.isLt)).eval (Verification.environment (project mode logical)) = 0 := by
  have present : targets[i.val]'(by change i.val < 26; exact i.isLt) ∈ targets := List.getElem_mem _
  have scope : ∀ j ∈ CleanExpression.inputs (substitute (targetSymbol mode) targets[i.val]), j < 137 := by
    intro j inside
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (target_scope mode) _ present) j inside)
  have zero := CleanExpression.of_combination (substitute (targetSymbol mode) targets[i.val]) (Fin.ofNat 137)
    (relations mode) certificate checked (fun index : Fin 137 => logical index.val) holds
    (Verification.environment logical) (finite_same logical _ scope)
  exact (target_eval mode logical targets[i.val]).symm.trans zero

theorem equations (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (holds : ∀ e ∈ source, e.eval (Verification.environment logical) = 0) :
    ∀ e ∈ targets, e.eval (Verification.environment (project mode logical)) = 0 := by
  have accepted := source_satisfied mode logical compatible holds
  intro e present
  obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp present
  change i < 26 at bound
  cases mode with
  | jal =>
    interval_cases i
    · exact target_zero .jal logical accepted ⟨0,by decide⟩ jalCombination0 jalChecked0
    · exact target_zero .jal logical accepted ⟨1,by decide⟩ jalCombination1 jalChecked1
    · exact target_zero .jal logical accepted ⟨2,by decide⟩ jalCombination2 jalChecked2
    · exact target_zero .jal logical accepted ⟨3,by decide⟩ jalCombination3 jalChecked3
    · exact target_zero .jal logical accepted ⟨4,by decide⟩ jalCombination4 jalChecked4
    · exact target_zero .jal logical accepted ⟨5,by decide⟩ jalCombination5 jalChecked5
    · exact target_zero .jal logical accepted ⟨6,by decide⟩ jalCombination6 jalChecked6
    · exact target_zero .jal logical accepted ⟨7,by decide⟩ jalCombination7 jalChecked7
    · exact target_zero .jal logical accepted ⟨8,by decide⟩ jalCombination8 jalChecked8
    · exact target_zero .jal logical accepted ⟨9,by decide⟩ jalCombination9 jalChecked9
    · exact target_zero .jal logical accepted ⟨10,by decide⟩ jalCombination10 jalChecked10
    · exact target_zero .jal logical accepted ⟨11,by decide⟩ jalCombination11 jalChecked11
    · exact target_zero .jal logical accepted ⟨12,by decide⟩ jalCombination12 jalChecked12
    · exact target_zero .jal logical accepted ⟨13,by decide⟩ jalCombination13 jalChecked13
    · exact target_zero .jal logical accepted ⟨14,by decide⟩ jalCombination14 jalChecked14
    · exact target_zero .jal logical accepted ⟨15,by decide⟩ jalCombination15 jalChecked15
    · exact target_zero .jal logical accepted ⟨16,by decide⟩ jalCombination16 jalChecked16
    · exact target_zero .jal logical accepted ⟨17,by decide⟩ jalCombination17 jalChecked17
    · exact target_zero .jal logical accepted ⟨18,by decide⟩ jalCombination18 jalChecked18
    · exact target_zero .jal logical accepted ⟨19,by decide⟩ jalCombination19 jalChecked19
    · exact target_zero .jal logical accepted ⟨20,by decide⟩ jalCombination20 jalChecked20
    · exact target_zero .jal logical accepted ⟨21,by decide⟩ jalCombination21 jalChecked21
    · exact target_zero .jal logical accepted ⟨22,by decide⟩ jalCombination22 jalChecked22
    · exact target_zero .jal logical accepted ⟨23,by decide⟩ jalCombination23 jalChecked23
    · exact target_zero .jal logical accepted ⟨24,by decide⟩ jalCombination24 jalChecked24
    · exact target_zero .jal logical accepted ⟨25,by decide⟩ jalCombination25 jalChecked25
  | jalr =>
    interval_cases i
    · exact target_zero .jalr logical accepted ⟨0,by decide⟩ jalrCombination0 jalrChecked0
    · exact target_zero .jalr logical accepted ⟨1,by decide⟩ jalrCombination1 jalrChecked1
    · exact target_zero .jalr logical accepted ⟨2,by decide⟩ jalrCombination2 jalrChecked2
    · exact target_zero .jalr logical accepted ⟨3,by decide⟩ jalrCombination3 jalrChecked3
    · exact target_zero .jalr logical accepted ⟨4,by decide⟩ jalrCombination4 jalrChecked4
    · exact target_zero .jalr logical accepted ⟨5,by decide⟩ jalrCombination5 jalrChecked5
    · exact target_zero .jalr logical accepted ⟨6,by decide⟩ jalrCombination6 jalrChecked6
    · exact target_zero .jalr logical accepted ⟨7,by decide⟩ jalrCombination7 jalrChecked7
    · exact target_zero .jalr logical accepted ⟨8,by decide⟩ jalrCombination8 jalrChecked8
    · exact target_zero .jalr logical accepted ⟨9,by decide⟩ jalrCombination9 jalrChecked9
    · exact target_zero .jalr logical accepted ⟨10,by decide⟩ jalrCombination10 jalrChecked10
    · exact target_zero .jalr logical accepted ⟨11,by decide⟩ jalrCombination11 jalrChecked11
    · exact target_zero .jalr logical accepted ⟨12,by decide⟩ jalrCombination12 jalrChecked12
    · exact target_zero .jalr logical accepted ⟨13,by decide⟩ jalrCombination13 jalrChecked13
    · exact target_zero .jalr logical accepted ⟨14,by decide⟩ jalrCombination14 jalrChecked14
    · exact target_zero .jalr logical accepted ⟨15,by decide⟩ jalrCombination15 jalrChecked15
    · exact target_zero .jalr logical accepted ⟨16,by decide⟩ jalrCombination16 jalrChecked16
    · exact target_zero .jalr logical accepted ⟨17,by decide⟩ jalrCombination17 jalrChecked17
    · exact target_zero .jalr logical accepted ⟨18,by decide⟩ jalrCombination18 jalrChecked18
    · exact target_zero .jalr logical accepted ⟨19,by decide⟩ jalrCombination19 jalrChecked19
    · exact target_zero .jalr logical accepted ⟨20,by decide⟩ jalrCombination20 jalrChecked20
    · exact target_zero .jalr logical accepted ⟨21,by decide⟩ jalrCombination21 jalrChecked21
    · exact target_zero .jalr logical accepted ⟨22,by decide⟩ jalrCombination22 jalrChecked22
    · exact target_zero .jalr logical accepted ⟨23,by decide⟩ jalrCombination23 jalrChecked23
    · exact target_zero .jalr logical accepted ⟨24,by decide⟩ jalrCombination24 jalrChecked24
    · exact target_zero .jalr logical accepted ⟨25,by decide⟩ jalrCombination25 jalrChecked25
  | slt =>
    interval_cases i
    · exact target_zero .slt logical accepted ⟨0,by decide⟩ sltCombination0 sltChecked0
    · exact target_zero .slt logical accepted ⟨1,by decide⟩ sltCombination1 sltChecked1
    · exact target_zero .slt logical accepted ⟨2,by decide⟩ sltCombination2 sltChecked2
    · exact target_zero .slt logical accepted ⟨3,by decide⟩ sltCombination3 sltChecked3
    · exact target_zero .slt logical accepted ⟨4,by decide⟩ sltCombination4 sltChecked4
    · exact target_zero .slt logical accepted ⟨5,by decide⟩ sltCombination5 sltChecked5
    · exact target_zero .slt logical accepted ⟨6,by decide⟩ sltCombination6 sltChecked6
    · exact target_zero .slt logical accepted ⟨7,by decide⟩ sltCombination7 sltChecked7
    · exact target_zero .slt logical accepted ⟨8,by decide⟩ sltCombination8 sltChecked8
    · exact target_zero .slt logical accepted ⟨9,by decide⟩ sltCombination9 sltChecked9
    · exact target_zero .slt logical accepted ⟨10,by decide⟩ sltCombination10 sltChecked10
    · exact target_zero .slt logical accepted ⟨11,by decide⟩ sltCombination11 sltChecked11
    · exact target_zero .slt logical accepted ⟨12,by decide⟩ sltCombination12 sltChecked12
    · exact target_zero .slt logical accepted ⟨13,by decide⟩ sltCombination13 sltChecked13
    · exact target_zero .slt logical accepted ⟨14,by decide⟩ sltCombination14 sltChecked14
    · exact target_zero .slt logical accepted ⟨15,by decide⟩ sltCombination15 sltChecked15
    · exact target_zero .slt logical accepted ⟨16,by decide⟩ sltCombination16 sltChecked16
    · exact target_zero .slt logical accepted ⟨17,by decide⟩ sltCombination17 sltChecked17
    · exact target_zero .slt logical accepted ⟨18,by decide⟩ sltCombination18 sltChecked18
    · exact target_zero .slt logical accepted ⟨19,by decide⟩ sltCombination19 sltChecked19
    · exact target_zero .slt logical accepted ⟨20,by decide⟩ sltCombination20 sltChecked20
    · exact target_zero .slt logical accepted ⟨21,by decide⟩ sltCombination21 sltChecked21
    · exact target_zero .slt logical accepted ⟨22,by decide⟩ sltCombination22 sltChecked22
    · exact target_zero .slt logical accepted ⟨23,by decide⟩ sltCombination23 sltChecked23
    · exact target_zero .slt logical accepted ⟨24,by decide⟩ sltCombination24 sltChecked24
    · exact target_zero .slt logical accepted ⟨25,by decide⟩ sltCombination25 sltChecked25
  | branch =>
    interval_cases i
    · exact target_zero .branch logical accepted ⟨0,by decide⟩ branchCombination0 branchChecked0
    · exact target_zero .branch logical accepted ⟨1,by decide⟩ branchCombination1 branchChecked1
    · exact target_zero .branch logical accepted ⟨2,by decide⟩ branchCombination2 branchChecked2
    · exact target_zero .branch logical accepted ⟨3,by decide⟩ branchCombination3 branchChecked3
    · exact target_zero .branch logical accepted ⟨4,by decide⟩ branchCombination4 branchChecked4
    · exact target_zero .branch logical accepted ⟨5,by decide⟩ branchCombination5 branchChecked5
    · exact target_zero .branch logical accepted ⟨6,by decide⟩ branchCombination6 branchChecked6
    · exact target_zero .branch logical accepted ⟨7,by decide⟩ branchCombination7 branchChecked7
    · exact target_zero .branch logical accepted ⟨8,by decide⟩ branchCombination8 branchChecked8
    · exact target_zero .branch logical accepted ⟨9,by decide⟩ branchCombination9 branchChecked9
    · exact target_zero .branch logical accepted ⟨10,by decide⟩ branchCombination10 branchChecked10
    · exact target_zero .branch logical accepted ⟨11,by decide⟩ branchCombination11 branchChecked11
    · exact target_zero .branch logical accepted ⟨12,by decide⟩ branchCombination12 branchChecked12
    · exact target_zero .branch logical accepted ⟨13,by decide⟩ branchCombination13 branchChecked13
    · exact target_zero .branch logical accepted ⟨14,by decide⟩ branchCombination14 branchChecked14
    · exact target_zero .branch logical accepted ⟨15,by decide⟩ branchCombination15 branchChecked15
    · exact target_zero .branch logical accepted ⟨16,by decide⟩ branchCombination16 branchChecked16
    · exact target_zero .branch logical accepted ⟨17,by decide⟩ branchCombination17 branchChecked17
    · exact target_zero .branch logical accepted ⟨18,by decide⟩ branchCombination18 branchChecked18
    · exact target_zero .branch logical accepted ⟨19,by decide⟩ branchCombination19 branchChecked19
    · exact target_zero .branch logical accepted ⟨20,by decide⟩ branchCombination20 branchChecked20
    · exact target_zero .branch logical accepted ⟨21,by decide⟩ branchCombination21 branchChecked21
    · exact target_zero .branch logical accepted ⟨22,by decide⟩ branchCombination22 branchChecked22
    · exact target_zero .branch logical accepted ⟨23,by decide⟩ branchCombination23 branchChecked23
    · exact target_zero .branch logical accepted ⟨24,by decide⟩ branchCombination24 branchChecked24
    · exact target_zero .branch logical accepted ⟨25,by decide⟩ branchCombination25 branchChecked25

end Airbender.Compiler.CPUCompleteness.Jump

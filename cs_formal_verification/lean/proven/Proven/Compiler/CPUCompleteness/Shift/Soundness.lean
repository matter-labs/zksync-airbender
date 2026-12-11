module
public import Proven.Compiler.CPUCompleteness.Shift.Shift
public import Proven.Compiler.CPUCompleteness.Shift.Xor
public import Proven.Compiler.CPUCompleteness.Shift.Or
public import Proven.Compiler.CPUCompleteness.Shift.And

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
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
    (i : Fin 52) (certificate : Combination (relations mode))
    (checked : equal (CleanExpression.polynomial (Fin.ofNat 137)
      (substitute (targetSymbol mode) (targets[i.val]'(by change i.val < 52; exact i.isLt))))
      (combination (relations mode) certificate) = true) :
    (targets[i.val]'(by change i.val < 52; exact i.isLt)).eval (Verification.environment (project mode logical)) = 0 := by
  have present : targets[i.val]'(by change i.val < 52; exact i.isLt) ∈ targets := List.getElem_mem _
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
  change i < 52 at bound
  cases mode with
  | shift =>
    interval_cases i
    · exact target_zero .shift logical accepted ⟨0,by decide⟩ shiftCombination0 shiftChecked0
    · exact target_zero .shift logical accepted ⟨1,by decide⟩ shiftCombination1 shiftChecked1
    · exact target_zero .shift logical accepted ⟨2,by decide⟩ shiftCombination2 shiftChecked2
    · exact target_zero .shift logical accepted ⟨3,by decide⟩ shiftCombination3 shiftChecked3
    · exact target_zero .shift logical accepted ⟨4,by decide⟩ shiftCombination4 shiftChecked4
    · exact target_zero .shift logical accepted ⟨5,by decide⟩ shiftCombination5 shiftChecked5
    · exact target_zero .shift logical accepted ⟨6,by decide⟩ shiftCombination6 shiftChecked6
    · exact target_zero .shift logical accepted ⟨7,by decide⟩ shiftCombination7 shiftChecked7
    · exact target_zero .shift logical accepted ⟨8,by decide⟩ shiftCombination8 shiftChecked8
    · exact target_zero .shift logical accepted ⟨9,by decide⟩ shiftCombination9 shiftChecked9
    · exact target_zero .shift logical accepted ⟨10,by decide⟩ shiftCombination10 shiftChecked10
    · exact target_zero .shift logical accepted ⟨11,by decide⟩ shiftCombination11 shiftChecked11
    · exact target_zero .shift logical accepted ⟨12,by decide⟩ shiftCombination12 shiftChecked12
    · exact target_zero .shift logical accepted ⟨13,by decide⟩ shiftCombination13 shiftChecked13
    · exact target_zero .shift logical accepted ⟨14,by decide⟩ shiftCombination14 shiftChecked14
    · exact target_zero .shift logical accepted ⟨15,by decide⟩ shiftCombination15 shiftChecked15
    · exact target_zero .shift logical accepted ⟨16,by decide⟩ shiftCombination16 shiftChecked16
    · exact target_zero .shift logical accepted ⟨17,by decide⟩ shiftCombination17 shiftChecked17
    · exact target_zero .shift logical accepted ⟨18,by decide⟩ shiftCombination18 shiftChecked18
    · exact target_zero .shift logical accepted ⟨19,by decide⟩ shiftCombination19 shiftChecked19
    · exact target_zero .shift logical accepted ⟨20,by decide⟩ shiftCombination20 shiftChecked20
    · exact target_zero .shift logical accepted ⟨21,by decide⟩ shiftCombination21 shiftChecked21
    · exact target_zero .shift logical accepted ⟨22,by decide⟩ shiftCombination22 shiftChecked22
    · exact target_zero .shift logical accepted ⟨23,by decide⟩ shiftCombination23 shiftChecked23
    · exact target_zero .shift logical accepted ⟨24,by decide⟩ shiftCombination24 shiftChecked24
    · exact target_zero .shift logical accepted ⟨25,by decide⟩ shiftCombination25 shiftChecked25
    · exact target_zero .shift logical accepted ⟨26,by decide⟩ shiftCombination26 shiftChecked26
    · exact target_zero .shift logical accepted ⟨27,by decide⟩ shiftCombination27 shiftChecked27
    · exact target_zero .shift logical accepted ⟨28,by decide⟩ shiftCombination28 shiftChecked28
    · exact target_zero .shift logical accepted ⟨29,by decide⟩ shiftCombination29 shiftChecked29
    · exact target_zero .shift logical accepted ⟨30,by decide⟩ shiftCombination30 shiftChecked30
    · exact target_zero .shift logical accepted ⟨31,by decide⟩ shiftCombination31 shiftChecked31
    · exact target_zero .shift logical accepted ⟨32,by decide⟩ shiftCombination32 shiftChecked32
    · exact target_zero .shift logical accepted ⟨33,by decide⟩ shiftCombination33 shiftChecked33
    · exact target_zero .shift logical accepted ⟨34,by decide⟩ shiftCombination34 shiftChecked34
    · exact target_zero .shift logical accepted ⟨35,by decide⟩ shiftCombination35 shiftChecked35
    · exact target_zero .shift logical accepted ⟨36,by decide⟩ shiftCombination36 shiftChecked36
    · exact target_zero .shift logical accepted ⟨37,by decide⟩ shiftCombination37 shiftChecked37
    · exact target_zero .shift logical accepted ⟨38,by decide⟩ shiftCombination38 shiftChecked38
    · exact target_zero .shift logical accepted ⟨39,by decide⟩ shiftCombination39 shiftChecked39
    · exact target_zero .shift logical accepted ⟨40,by decide⟩ shiftCombination40 shiftChecked40
    · exact target_zero .shift logical accepted ⟨41,by decide⟩ shiftCombination41 shiftChecked41
    · exact target_zero .shift logical accepted ⟨42,by decide⟩ shiftCombination42 shiftChecked42
    · exact target_zero .shift logical accepted ⟨43,by decide⟩ shiftCombination43 shiftChecked43
    · exact target_zero .shift logical accepted ⟨44,by decide⟩ shiftCombination44 shiftChecked44
    · exact target_zero .shift logical accepted ⟨45,by decide⟩ shiftCombination45 shiftChecked45
    · exact target_zero .shift logical accepted ⟨46,by decide⟩ shiftCombination46 shiftChecked46
    · exact target_zero .shift logical accepted ⟨47,by decide⟩ shiftCombination47 shiftChecked47
    · exact target_zero .shift logical accepted ⟨48,by decide⟩ shiftCombination48 shiftChecked48
    · exact target_zero .shift logical accepted ⟨49,by decide⟩ shiftCombination49 shiftChecked49
    · exact target_zero .shift logical accepted ⟨50,by decide⟩ shiftCombination50 shiftChecked50
    · exact target_zero .shift logical accepted ⟨51,by decide⟩ shiftCombination51 shiftChecked51
  | xor =>
    interval_cases i
    · exact target_zero .xor logical accepted ⟨0,by decide⟩ xorCombination0 xorChecked0
    · exact target_zero .xor logical accepted ⟨1,by decide⟩ xorCombination1 xorChecked1
    · exact target_zero .xor logical accepted ⟨2,by decide⟩ xorCombination2 xorChecked2
    · exact target_zero .xor logical accepted ⟨3,by decide⟩ xorCombination3 xorChecked3
    · exact target_zero .xor logical accepted ⟨4,by decide⟩ xorCombination4 xorChecked4
    · exact target_zero .xor logical accepted ⟨5,by decide⟩ xorCombination5 xorChecked5
    · exact target_zero .xor logical accepted ⟨6,by decide⟩ xorCombination6 xorChecked6
    · exact target_zero .xor logical accepted ⟨7,by decide⟩ xorCombination7 xorChecked7
    · exact target_zero .xor logical accepted ⟨8,by decide⟩ xorCombination8 xorChecked8
    · exact target_zero .xor logical accepted ⟨9,by decide⟩ xorCombination9 xorChecked9
    · exact target_zero .xor logical accepted ⟨10,by decide⟩ xorCombination10 xorChecked10
    · exact target_zero .xor logical accepted ⟨11,by decide⟩ xorCombination11 xorChecked11
    · exact target_zero .xor logical accepted ⟨12,by decide⟩ xorCombination12 xorChecked12
    · exact target_zero .xor logical accepted ⟨13,by decide⟩ xorCombination13 xorChecked13
    · exact target_zero .xor logical accepted ⟨14,by decide⟩ xorCombination14 xorChecked14
    · exact target_zero .xor logical accepted ⟨15,by decide⟩ xorCombination15 xorChecked15
    · exact target_zero .xor logical accepted ⟨16,by decide⟩ xorCombination16 xorChecked16
    · exact target_zero .xor logical accepted ⟨17,by decide⟩ xorCombination17 xorChecked17
    · exact target_zero .xor logical accepted ⟨18,by decide⟩ xorCombination18 xorChecked18
    · exact target_zero .xor logical accepted ⟨19,by decide⟩ xorCombination19 xorChecked19
    · exact target_zero .xor logical accepted ⟨20,by decide⟩ xorCombination20 xorChecked20
    · exact target_zero .xor logical accepted ⟨21,by decide⟩ xorCombination21 xorChecked21
    · exact target_zero .xor logical accepted ⟨22,by decide⟩ xorCombination22 xorChecked22
    · exact target_zero .xor logical accepted ⟨23,by decide⟩ xorCombination23 xorChecked23
    · exact target_zero .xor logical accepted ⟨24,by decide⟩ xorCombination24 xorChecked24
    · exact target_zero .xor logical accepted ⟨25,by decide⟩ xorCombination25 xorChecked25
    · exact target_zero .xor logical accepted ⟨26,by decide⟩ xorCombination26 xorChecked26
    · exact target_zero .xor logical accepted ⟨27,by decide⟩ xorCombination27 xorChecked27
    · exact target_zero .xor logical accepted ⟨28,by decide⟩ xorCombination28 xorChecked28
    · exact target_zero .xor logical accepted ⟨29,by decide⟩ xorCombination29 xorChecked29
    · exact target_zero .xor logical accepted ⟨30,by decide⟩ xorCombination30 xorChecked30
    · exact target_zero .xor logical accepted ⟨31,by decide⟩ xorCombination31 xorChecked31
    · exact target_zero .xor logical accepted ⟨32,by decide⟩ xorCombination32 xorChecked32
    · exact target_zero .xor logical accepted ⟨33,by decide⟩ xorCombination33 xorChecked33
    · exact target_zero .xor logical accepted ⟨34,by decide⟩ xorCombination34 xorChecked34
    · exact target_zero .xor logical accepted ⟨35,by decide⟩ xorCombination35 xorChecked35
    · exact target_zero .xor logical accepted ⟨36,by decide⟩ xorCombination36 xorChecked36
    · exact target_zero .xor logical accepted ⟨37,by decide⟩ xorCombination37 xorChecked37
    · exact target_zero .xor logical accepted ⟨38,by decide⟩ xorCombination38 xorChecked38
    · exact target_zero .xor logical accepted ⟨39,by decide⟩ xorCombination39 xorChecked39
    · exact target_zero .xor logical accepted ⟨40,by decide⟩ xorCombination40 xorChecked40
    · exact target_zero .xor logical accepted ⟨41,by decide⟩ xorCombination41 xorChecked41
    · exact target_zero .xor logical accepted ⟨42,by decide⟩ xorCombination42 xorChecked42
    · exact target_zero .xor logical accepted ⟨43,by decide⟩ xorCombination43 xorChecked43
    · exact target_zero .xor logical accepted ⟨44,by decide⟩ xorCombination44 xorChecked44
    · exact target_zero .xor logical accepted ⟨45,by decide⟩ xorCombination45 xorChecked45
    · exact target_zero .xor logical accepted ⟨46,by decide⟩ xorCombination46 xorChecked46
    · exact target_zero .xor logical accepted ⟨47,by decide⟩ xorCombination47 xorChecked47
    · exact target_zero .xor logical accepted ⟨48,by decide⟩ xorCombination48 xorChecked48
    · exact target_zero .xor logical accepted ⟨49,by decide⟩ xorCombination49 xorChecked49
    · exact target_zero .xor logical accepted ⟨50,by decide⟩ xorCombination50 xorChecked50
    · exact target_zero .xor logical accepted ⟨51,by decide⟩ xorCombination51 xorChecked51
  | or =>
    interval_cases i
    · exact target_zero .or logical accepted ⟨0,by decide⟩ orCombination0 orChecked0
    · exact target_zero .or logical accepted ⟨1,by decide⟩ orCombination1 orChecked1
    · exact target_zero .or logical accepted ⟨2,by decide⟩ orCombination2 orChecked2
    · exact target_zero .or logical accepted ⟨3,by decide⟩ orCombination3 orChecked3
    · exact target_zero .or logical accepted ⟨4,by decide⟩ orCombination4 orChecked4
    · exact target_zero .or logical accepted ⟨5,by decide⟩ orCombination5 orChecked5
    · exact target_zero .or logical accepted ⟨6,by decide⟩ orCombination6 orChecked6
    · exact target_zero .or logical accepted ⟨7,by decide⟩ orCombination7 orChecked7
    · exact target_zero .or logical accepted ⟨8,by decide⟩ orCombination8 orChecked8
    · exact target_zero .or logical accepted ⟨9,by decide⟩ orCombination9 orChecked9
    · exact target_zero .or logical accepted ⟨10,by decide⟩ orCombination10 orChecked10
    · exact target_zero .or logical accepted ⟨11,by decide⟩ orCombination11 orChecked11
    · exact target_zero .or logical accepted ⟨12,by decide⟩ orCombination12 orChecked12
    · exact target_zero .or logical accepted ⟨13,by decide⟩ orCombination13 orChecked13
    · exact target_zero .or logical accepted ⟨14,by decide⟩ orCombination14 orChecked14
    · exact target_zero .or logical accepted ⟨15,by decide⟩ orCombination15 orChecked15
    · exact target_zero .or logical accepted ⟨16,by decide⟩ orCombination16 orChecked16
    · exact target_zero .or logical accepted ⟨17,by decide⟩ orCombination17 orChecked17
    · exact target_zero .or logical accepted ⟨18,by decide⟩ orCombination18 orChecked18
    · exact target_zero .or logical accepted ⟨19,by decide⟩ orCombination19 orChecked19
    · exact target_zero .or logical accepted ⟨20,by decide⟩ orCombination20 orChecked20
    · exact target_zero .or logical accepted ⟨21,by decide⟩ orCombination21 orChecked21
    · exact target_zero .or logical accepted ⟨22,by decide⟩ orCombination22 orChecked22
    · exact target_zero .or logical accepted ⟨23,by decide⟩ orCombination23 orChecked23
    · exact target_zero .or logical accepted ⟨24,by decide⟩ orCombination24 orChecked24
    · exact target_zero .or logical accepted ⟨25,by decide⟩ orCombination25 orChecked25
    · exact target_zero .or logical accepted ⟨26,by decide⟩ orCombination26 orChecked26
    · exact target_zero .or logical accepted ⟨27,by decide⟩ orCombination27 orChecked27
    · exact target_zero .or logical accepted ⟨28,by decide⟩ orCombination28 orChecked28
    · exact target_zero .or logical accepted ⟨29,by decide⟩ orCombination29 orChecked29
    · exact target_zero .or logical accepted ⟨30,by decide⟩ orCombination30 orChecked30
    · exact target_zero .or logical accepted ⟨31,by decide⟩ orCombination31 orChecked31
    · exact target_zero .or logical accepted ⟨32,by decide⟩ orCombination32 orChecked32
    · exact target_zero .or logical accepted ⟨33,by decide⟩ orCombination33 orChecked33
    · exact target_zero .or logical accepted ⟨34,by decide⟩ orCombination34 orChecked34
    · exact target_zero .or logical accepted ⟨35,by decide⟩ orCombination35 orChecked35
    · exact target_zero .or logical accepted ⟨36,by decide⟩ orCombination36 orChecked36
    · exact target_zero .or logical accepted ⟨37,by decide⟩ orCombination37 orChecked37
    · exact target_zero .or logical accepted ⟨38,by decide⟩ orCombination38 orChecked38
    · exact target_zero .or logical accepted ⟨39,by decide⟩ orCombination39 orChecked39
    · exact target_zero .or logical accepted ⟨40,by decide⟩ orCombination40 orChecked40
    · exact target_zero .or logical accepted ⟨41,by decide⟩ orCombination41 orChecked41
    · exact target_zero .or logical accepted ⟨42,by decide⟩ orCombination42 orChecked42
    · exact target_zero .or logical accepted ⟨43,by decide⟩ orCombination43 orChecked43
    · exact target_zero .or logical accepted ⟨44,by decide⟩ orCombination44 orChecked44
    · exact target_zero .or logical accepted ⟨45,by decide⟩ orCombination45 orChecked45
    · exact target_zero .or logical accepted ⟨46,by decide⟩ orCombination46 orChecked46
    · exact target_zero .or logical accepted ⟨47,by decide⟩ orCombination47 orChecked47
    · exact target_zero .or logical accepted ⟨48,by decide⟩ orCombination48 orChecked48
    · exact target_zero .or logical accepted ⟨49,by decide⟩ orCombination49 orChecked49
    · exact target_zero .or logical accepted ⟨50,by decide⟩ orCombination50 orChecked50
    · exact target_zero .or logical accepted ⟨51,by decide⟩ orCombination51 orChecked51
  | and =>
    interval_cases i
    · exact target_zero .and logical accepted ⟨0,by decide⟩ andCombination0 andChecked0
    · exact target_zero .and logical accepted ⟨1,by decide⟩ andCombination1 andChecked1
    · exact target_zero .and logical accepted ⟨2,by decide⟩ andCombination2 andChecked2
    · exact target_zero .and logical accepted ⟨3,by decide⟩ andCombination3 andChecked3
    · exact target_zero .and logical accepted ⟨4,by decide⟩ andCombination4 andChecked4
    · exact target_zero .and logical accepted ⟨5,by decide⟩ andCombination5 andChecked5
    · exact target_zero .and logical accepted ⟨6,by decide⟩ andCombination6 andChecked6
    · exact target_zero .and logical accepted ⟨7,by decide⟩ andCombination7 andChecked7
    · exact target_zero .and logical accepted ⟨8,by decide⟩ andCombination8 andChecked8
    · exact target_zero .and logical accepted ⟨9,by decide⟩ andCombination9 andChecked9
    · exact target_zero .and logical accepted ⟨10,by decide⟩ andCombination10 andChecked10
    · exact target_zero .and logical accepted ⟨11,by decide⟩ andCombination11 andChecked11
    · exact target_zero .and logical accepted ⟨12,by decide⟩ andCombination12 andChecked12
    · exact target_zero .and logical accepted ⟨13,by decide⟩ andCombination13 andChecked13
    · exact target_zero .and logical accepted ⟨14,by decide⟩ andCombination14 andChecked14
    · exact target_zero .and logical accepted ⟨15,by decide⟩ andCombination15 andChecked15
    · exact target_zero .and logical accepted ⟨16,by decide⟩ andCombination16 andChecked16
    · exact target_zero .and logical accepted ⟨17,by decide⟩ andCombination17 andChecked17
    · exact target_zero .and logical accepted ⟨18,by decide⟩ andCombination18 andChecked18
    · exact target_zero .and logical accepted ⟨19,by decide⟩ andCombination19 andChecked19
    · exact target_zero .and logical accepted ⟨20,by decide⟩ andCombination20 andChecked20
    · exact target_zero .and logical accepted ⟨21,by decide⟩ andCombination21 andChecked21
    · exact target_zero .and logical accepted ⟨22,by decide⟩ andCombination22 andChecked22
    · exact target_zero .and logical accepted ⟨23,by decide⟩ andCombination23 andChecked23
    · exact target_zero .and logical accepted ⟨24,by decide⟩ andCombination24 andChecked24
    · exact target_zero .and logical accepted ⟨25,by decide⟩ andCombination25 andChecked25
    · exact target_zero .and logical accepted ⟨26,by decide⟩ andCombination26 andChecked26
    · exact target_zero .and logical accepted ⟨27,by decide⟩ andCombination27 andChecked27
    · exact target_zero .and logical accepted ⟨28,by decide⟩ andCombination28 andChecked28
    · exact target_zero .and logical accepted ⟨29,by decide⟩ andCombination29 andChecked29
    · exact target_zero .and logical accepted ⟨30,by decide⟩ andCombination30 andChecked30
    · exact target_zero .and logical accepted ⟨31,by decide⟩ andCombination31 andChecked31
    · exact target_zero .and logical accepted ⟨32,by decide⟩ andCombination32 andChecked32
    · exact target_zero .and logical accepted ⟨33,by decide⟩ andCombination33 andChecked33
    · exact target_zero .and logical accepted ⟨34,by decide⟩ andCombination34 andChecked34
    · exact target_zero .and logical accepted ⟨35,by decide⟩ andCombination35 andChecked35
    · exact target_zero .and logical accepted ⟨36,by decide⟩ andCombination36 andChecked36
    · exact target_zero .and logical accepted ⟨37,by decide⟩ andCombination37 andChecked37
    · exact target_zero .and logical accepted ⟨38,by decide⟩ andCombination38 andChecked38
    · exact target_zero .and logical accepted ⟨39,by decide⟩ andCombination39 andChecked39
    · exact target_zero .and logical accepted ⟨40,by decide⟩ andCombination40 andChecked40
    · exact target_zero .and logical accepted ⟨41,by decide⟩ andCombination41 andChecked41
    · exact target_zero .and logical accepted ⟨42,by decide⟩ andCombination42 andChecked42
    · exact target_zero .and logical accepted ⟨43,by decide⟩ andCombination43 andChecked43
    · exact target_zero .and logical accepted ⟨44,by decide⟩ andCombination44 andChecked44
    · exact target_zero .and logical accepted ⟨45,by decide⟩ andCombination45 andChecked45
    · exact target_zero .and logical accepted ⟨46,by decide⟩ andCombination46 andChecked46
    · exact target_zero .and logical accepted ⟨47,by decide⟩ andCombination47 andChecked47
    · exact target_zero .and logical accepted ⟨48,by decide⟩ andCombination48 andChecked48
    · exact target_zero .and logical accepted ⟨49,by decide⟩ andCombination49 andChecked49
    · exact target_zero .and logical accepted ⟨50,by decide⟩ andCombination50 andChecked50
    · exact target_zero .and logical accepted ⟨51,by decide⟩ andCombination51 andChecked51

end Airbender.Compiler.CPUCompleteness.Shift

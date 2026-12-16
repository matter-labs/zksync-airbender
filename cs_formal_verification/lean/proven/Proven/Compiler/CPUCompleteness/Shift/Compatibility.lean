module
public import Proven.Compiler.CPUCompleteness.Shift.Native
public import Proven.UnifiedReduced.Standard.Construction.Binary.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.Shift.FieldRow

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def binaryMode : Binary.Mode → Mode | .xor => .xor | .or => .or | .and => .and

def special (i : Nat) : Prop :=
  i = 4 ∨ (10 ≤ i ∧ i < 30) ∨ (58 ≤ i ∧ i < 74) ∨ i ∈ [81,86,95,104,113]

instance (i : Nat) : Decidable (special i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem symbol_unchanged (mode : Mode) (i : Nat) (outside : ¬special i) : symbol mode i = .var ⟨i⟩ := by
  have four : i ≠ 4 := by intro eq; exact outside (Or.inl eq)
  have region : ¬(10 ≤ i ∧ i < 30) := by intro h; exact outside (Or.inr (Or.inl h))
  have scratches : ¬(58 ≤ i ∧ i < 74) := by intro h; exact outside (Or.inr (Or.inr (Or.inl h)))
  have helpers : i ∉ [81,86,95,104,113] := by intro h; exact outside (Or.inr (Or.inr (Or.inr h)))
  have operation : i ≠ 26 ∧ i ≠ 27 := by omega
  have zeros : ¬((11 ≤ i ∧ i < 26) ∨ (28 ≤ i ∧ i < 30) ∨ i = 81) := by simp only [List.mem_cons,List.not_mem_nil,or_false] at helpers; omega
  have tags : i ∉ [10,86,95,104,113] := by simp only [List.mem_cons,List.not_mem_nil,or_false] at helpers ⊢; omega
  have parts : i ∉ [59,60,61,63,64,65,67,68,69,71,72,73] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  simp [symbol,four,operation,zeros,tags,parts]

theorem binary_compatible (mode : Binary.Mode) (s : Modular.FrameConstruction.Parameters) (args : Binary.Arguments) :
    Compatible (binaryMode mode) (Binary.assignment .babyBear mode s args) := by
  intro i
  by_cases inside : special i
  · rcases inside with eq | ⟨lower,upper⟩ | ⟨lower,upper⟩ | member
    · subst i; cases mode <;> rfl
    · interval_cases i <;> cases mode <;> rfl
    · interval_cases i <;> cases mode <;> rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> rfl
  · rw [symbol_unchanged _ _ inside]
    rfl

theorem immediate_compatible (mode : Binary.Mode) (s : Modular.FrameConstruction.Parameters) (args : BinaryImmediate.Arguments) :
    Compatible (binaryMode mode) (BinaryImmediate.assignment .babyBear mode s args) := by
  intro i
  by_cases inside : special i
  · rcases inside with eq | ⟨lower,upper⟩ | ⟨lower,upper⟩ | member
    · subst i; cases mode <;> rfl
    · interval_cases i <;> cases mode <;> rfl
    · interval_cases i <;> cases mode <;> rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> rfl
  · rw [symbol_unchanged _ _ inside]
    rfl

theorem shift_compatible (mode : Standard.Construction.Shift.Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Standard.Construction.Shift.Arguments) :
    Compatible .shift (Standard.Construction.Shift.assignment .babyBear mode s args) := by
  intro i
  by_cases inside : special i
  · rcases inside with eq | ⟨lower,upper⟩ | ⟨lower,upper⟩ | member
    · subst i; cases mode <;> rfl
    · interval_cases i <;> cases mode <;> rfl
    · interval_cases i <;> cases mode <;> rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> rfl
  · rw [symbol_unchanged _ _ inside]
    rfl

end Airbender.Compiler.CPUCompleteness.Shift

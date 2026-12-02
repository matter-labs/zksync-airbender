module
public import Proven.Compiler.CPUCompleteness.Jump.Native
public import Proven.UnifiedReduced.Standard.Construction.Control.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.Comparison.FieldRow

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic Trace UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def controlMode : Control.Mode → Mode
  | .jal => .jal | .jalr => .jalr | _ => .branch

theorem symbol_unchanged (mode : Mode) (i : Nat)
    (outside : ¬(i = 4 ∨ (11 ≤ i ∧ i < 30) ∨ i = 50 ∨ i = 51)) : symbol mode i = .var ⟨i⟩ := by
  have four : i ≠ 4 := by omega
  have operation : ¬(21 ≤ i ∧ i < 25) := by omega
  have discard : i ≠ 25 := by omega
  have low : i ≠ 50 := by omega
  have high : i ≠ 51 := by omega
  have flags : ¬((11 ≤ i ∧ i < 21) ∨ (26 ≤ i ∧ i < 30)) := by omega
  simp [symbol,four,operation,discard,low,high,flags]

theorem control_compatible (mode : Control.Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters) (args : Control.Arguments) :
    Compatible (controlMode mode) (Control.assignment .babyBear mode zero s args) := by
  intro i
  by_cases special : i = 4 ∨ (11 ≤ i ∧ i < 30) ∨ i = 50 ∨ i = 51
  · rcases special with equal | ⟨lower,upper⟩ | equal | equal
    · subst i; cases mode <;> cases zero <;> rfl
    · interval_cases i <;> cases mode <;> cases zero <;> rfl
    · subst i; cases mode <;> cases zero <;> rfl
    · subst i; cases mode <;> cases zero <;> rfl
  · rw [symbol_unchanged _ _ special]
    rfl

theorem comparison_compatible (mode : Comparison.Mode) (s : Modular.FrameConstruction.Parameters) (args : Comparison.Arguments) :
    Compatible .slt (Comparison.assignment .babyBear mode s args) := by
  intro i
  by_cases special : i = 4 ∨ (11 ≤ i ∧ i < 30) ∨ i = 50 ∨ i = 51
  · rcases special with equal | ⟨lower,upper⟩ | equal | equal
    · subst i; cases mode <;> rfl
    · interval_cases i <;> cases mode <;> rfl
    · subst i; cases mode <;> rfl
    · subst i; cases mode <;> rfl
  · rw [symbol_unchanged _ _ special]
    rfl

end Airbender.Compiler.CPUCompleteness.Jump

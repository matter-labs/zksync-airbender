module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem carryLow_bit (mode : Mode) (pc : Nat) (args : Arguments) :
    carryLow mode pc args = 0 ∨ carryLow mode pc args = 1 := by
  simp only [carryLow, borrowLow, first]
  split_ifs <;> simp_all

theorem carryHigh_bit (mode : Mode) (pc : Nat) (args : Arguments) :
    carryHigh mode pc args = 0 ∨ carryHigh mode pc args = 1 := by
  simp only [carryHigh, borrowHigh, first]
  split_ifs <;> simp_all

theorem extraLow_bit (mode : Mode) (pc : Nat) (args : Arguments) :
    extraLow mode pc args = 0 ∨ extraLow mode pc args = 1 := by
  simp only [extraLow, second]
  split_ifs <;> simp_all

theorem extraHigh_bit (mode : Mode) (pc : Nat) (args : Arguments) :
    extraHigh mode pc args = 0 ∨ extraHigh mode pc args = 1 := by
  simp only [extraHigh, second]
  split_ifs <;> simp_all

def carryValue (mode : Mode) (pc : Nat) (args : Arguments) : Fin 4 → Nat :=
  ![carryHigh mode pc args, carryLow mode pc args, extraLow mode pc args, extraHigh mode pc args]

theorem carryValue_bit (mode : Mode) (pc : Nat) (args : Arguments) (i : Fin 4) :
    carryValue mode pc args i = 0 ∨ carryValue mode pc args i = 1 := by
  fin_cases i
  · exact carryHigh_bit mode pc args
  · exact carryLow_bit mode pc args
  · exact extraLow_bit mode pc args
  · exact extraHigh_bit mode pc args

theorem column_value {p : Nat} (mode : Mode) (s : Parameters) (args : Arguments) (i : Fin 4) :
    s.frame.apply (assignment (p := p) mode s.pc args) (52 + i.val) = (carryValue mode s.pc args i : ZMod p) := by
  fin_cases i <;> cases mode <;> simp [Frame.apply, assignment, Mode.selector, carryValue]

theorem column_bit {p : Nat} (mode : Mode) (s : Parameters) (args : Arguments) (i : Fin 4) :
    s.frame.apply (assignment (p := p) mode s.pc args) (52 + i.val) *
      (s.frame.apply (assignment mode s.pc args) (52 + i.val) - 1) = 0 := by
  rw [column_value]
  rcases carryValue_bit mode s.pc args i with equal | equal <;> simp [equal]

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic

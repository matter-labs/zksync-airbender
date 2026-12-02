module
public import Proven.UnifiedReduced.Standard.Construction.Control.WordResolution

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem subtract_zero (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    Arithmetic.subOutput a b % 65536 + Arithmetic.subOutput a b / 65536 = 0 ↔ a = b := by
  have split := Nat.mod_add_div (Arithmetic.subOutput a b) 65536
  have eqn := Arithmetic.sub_equation a b ha hb
  unfold Arithmetic.borrowHigh at eqn
  split_ifs at eqn <;> omega

theorem resolve_value (mode : Mode) (s : Parameters) (args : Arguments) (pcFits : s.pc + 4 < 4294967296) :
    resolved mode s args = resolve mode.tag (readFirst mode args / 65536 / 32768 == 1)
      (readSecond mode args / 65536 / 32768 == 1) (highBorrow mode s args == 1) (zeroBit mode s args == 1) := by
  have a : readFirst mode args / 65536 / 32768 < 2 := by have h := first_bound mode args; omega
  have b : readSecond mode args / 65536 / 32768 < 2 := by have h := second_bound mode args; omega
  have c : highBorrow mode s args < 2 := by have h := high_borrow_bit mode s args pcFits; omega
  have d : zeroBit mode s args < 2 := by have h := zero_bit mode s args; omega
  have tag : mode.tag < 8 := by cases mode <;> decide
  exact key_resolution ⟨mode.tag, tag⟩ ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩ ⟨_, d⟩

theorem branch_resolved (mode : Mode) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) (branch : mode.family = .branch) :
    resolved mode s args = if mode.condition.holds args.first args.second then 1 else 0 := by
  have notJal : mode.family ≠ .jal := by rw [branch]; decide
  have first : readFirst mode args = args.first.toNat := by simp [readFirst, notJal]
  have second : readSecond mode args = args.second.toNat := by simp [readSecond, branch]
  have zero : zeroBit mode s args = if args.first = args.second then 1 else 0 := by
    simp only [zeroBit, difference, branch, ite_true, first, second]
    simp only [subtract_zero _ _ args.first.isLt args.second.isLt, BitVec.toNat_inj]
  have tag : mode.tag = JumpBranchSlt.Branch.rvFunct3 mode.condition := by cases mode <;> rfl
  rw [resolve_value mode s args pcFits, zero]
  simp only [highBorrow, branch, ↓reduceIte, first, second, tag]
  have equalityFlag : (args.first == args.second) = decide (args.first = args.second) := by
    by_cases same : args.first = args.second
    · simp [same]
    · rw [beq_eq_false_iff_ne.mpr same]
      simp [same]
  by_cases less : args.first.toNat < args.second.toNat
  all_goals by_cases same : args.first = args.second
  all_goals simpa [Arithmetic.borrowHigh, less, same, equalityFlag] using word_resolution mode.condition args.first args.second

end Airbender.UnifiedReduced.Standard.Construction.Control

module
public import Proven.Compiler.CPUCompleteness.MulDiv.Roles
public import Proven.Compiler.CPUCompleteness.MulDiv.Definitions

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def lowBorrow (mode : Mode) (args : Arguments) : Nat :=
  Standard.Construction.Arithmetic.borrowLow (remainder mode args) args.right.toNat

theorem comparison_low (mode : Mode) (args : Arguments) :
    (-30720 : F)*((comparison mode args%65536 : Nat)-((rword mode args).lo : Nat)+((dword args).lo : Nat)) =
      (lowBorrow mode args : F) := by
  have law := congrArg (fun n : Nat => (n : F))
    (Standard.Construction.Arithmetic.sub_limbs (remainder mode args) args.right.toNat
      (remainder_bound mode args) args.right.isLt).1
  push_cast at law
  have inverse : (-30720 : F)*65536 = 1 := by decide +kernel
  change (-30720 : F)*((comparison mode args%65536 : Nat)-(remainder mode args%65536 : Nat)+(args.right.toNat%65536 : Nat)) = _
  change ((comparison mode args%65536 : Nat) : F)+(args.right.toNat%65536 : Nat) =
    (remainder mode args%65536 : Nat)+65536*(lowBorrow mode args : F) at law
  linear_combination (-30720 : F)*law+(lowBorrow mode args : F)*inverse

theorem borrow_bit (mode : Mode) (args : Arguments) : lowBorrow mode args = 0 ∨ lowBorrow mode args = 1 := by
  unfold lowBorrow Standard.Construction.Arithmetic.borrowLow
  split <;> simp

theorem division_high_borrow (mode : Mode) (args : Arguments) (division : mode.division = true) :
    Standard.Construction.Arithmetic.borrowHigh (remainder mode args) args.right.toNat =
      if args.right.toNat = 0 then 0 else 1 := by
  by_cases zero : args.right.toNat = 0
  · simp [Standard.Construction.Arithmetic.borrowHigh,zero]
  · have positive : 0 < args.right.toNat := Nat.pos_of_ne_zero zero
    have smaller : remainder mode args < args.right.toNat := by
      simp only [remainder,division,ite_true,ite_eq_right zero]
      exact Nat.mod_lt _ positive
    simp only [Standard.Construction.Arithmetic.borrowHigh,smaller,ite_true,ite_eq_right zero]

theorem comparison_high (mode : Mode) (args : Arguments) (division : mode.division = true) :
    (65536 : F)*(1-(if args.right.toNat = 0 then 1 else 0 : F))+
      ((rword mode args).hi : Nat)-((dword args).hi : Nat)-(lowBorrow mode args : Nat)-
        (comparison mode args/65536 : Nat) = 0 := by
  have law := congrArg (fun n : Nat => (n : F))
    (Standard.Construction.Arithmetic.sub_limbs (remainder mode args) args.right.toNat
      (remainder_bound mode args) args.right.isLt).2
  rw [division_high_borrow mode args division] at law
  push_cast at law
  change ((comparison mode args/65536 : Nat) : F)+(args.right.toNat/65536 : Nat)+(lowBorrow mode args : Nat) =
    (remainder mode args/65536 : Nat)+65536*(if args.right.toNat = 0 then 0 else 1 : F) at law
  change (65536 : F)*(1-(if args.right.toNat = 0 then 1 else 0 : F))+
    (remainder mode args/65536 : Nat)-(args.right.toNat/65536 : Nat)-(lowBorrow mode args : Nat)-(comparison mode args/65536 : Nat) = 0
  by_cases zero : args.right.toNat = 0
  · simp only [zero,ite_true] at law ⊢
    linear_combination -law
  · simp only [ite_eq_right zero] at law ⊢
    linear_combination -law

end Airbender.Compiler.CPUCompleteness.MulDiv

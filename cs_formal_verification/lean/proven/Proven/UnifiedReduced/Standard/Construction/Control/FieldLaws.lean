module
public import Proven.UnifiedReduced.Standard.Construction.Control.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem low_addition (profile : Profile) (a b : Nat) :
    ((a % 65536 : Nat) : ZMod profile.modulus) + (b % 65536 : Nat) -
      ((a + b) % 4294967296 % 65536 : Nat) -
      65536 * ((a % 65536 + b % 65536) / 65536 : Nat) = 0 := by
  have eqn := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (addition_limbs a b).1
  push_cast at eqn
  linear_combination eqn

theorem high_addition (profile : Profile) (a b : Nat) :
    ((a / 65536 : Nat) : ZMod profile.modulus) + (b / 65536 : Nat) +
      ((a % 65536 + b % 65536) / 65536 : Nat) - ((a + b) % 4294967296 / 65536 : Nat) -
      65536 * ((a + b) / 4294967296 : Nat) = 0 := by
  have eqn := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (addition_limbs a b).2
  push_cast at eqn
  linear_combination eqn

theorem low_subtraction (profile : Profile) (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    ((Arithmetic.subOutput a b % 65536 : Nat) : ZMod profile.modulus) + (b % 65536 : Nat) -
      (a % 65536 : Nat) - 65536 * (Arithmetic.borrowLow a b : Nat) = 0 := by
  have eqn := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (Arithmetic.sub_limbs a b ha hb).1
  push_cast at eqn
  linear_combination eqn

theorem high_subtraction (profile : Profile) (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    ((Arithmetic.subOutput a b / 65536 : Nat) : ZMod profile.modulus) + (b / 65536 : Nat) +
      (Arithmetic.borrowLow a b : Nat) - (a / 65536 : Nat) - 65536 * (Arithmetic.borrowHigh a b : Nat) = 0 := by
  have eqn := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (Arithmetic.sub_limbs a b ha hb).2
  push_cast at eqn
  linear_combination eqn

end Airbender.UnifiedReduced.Standard.Construction.Control

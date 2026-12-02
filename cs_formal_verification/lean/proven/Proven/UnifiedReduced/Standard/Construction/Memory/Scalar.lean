module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

attribute [local simp] residual Arithmetic.add Arithmetic.sub Arithmetic.mul Arithmetic.v
  Expression.eval Verification.environment Modular.FrameConstruction.Frame.apply raw

theorem low_equation (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments) :
    (residual profile store 30).eval (Verification.environment (s.frame.apply (raw profile store rom args))) = 0 := by
  have eqn := Control.low_addition profile args.first.toNat args.immediate.toNat
  norm_num at eqn
  simp [address]
  linear_combination eqn

theorem high_equation (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments) :
    (residual profile store 31).eval (Verification.environment (s.frame.apply (raw profile store rom args))) = 0 := by
  have eqn := Control.high_addition profile args.first.toNat args.immediate.toNat
  simp [address]
  linear_combination eqn

theorem copy_low (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments) :
    (residual profile store 40).eval (Verification.environment (s.frame.apply (raw profile store rom args))) = 0 := by
  by_cases isROM : address args / 65536 < profile.romLimbs
  all_goals cases store <;> simp [romBit, output, isROM]

theorem copy_high (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments) :
    (residual profile store 41).eval (Verification.environment (s.frame.apply (raw profile store rom args))) = 0 := by
  by_cases isROM : address args / 65536 < profile.romLimbs
  all_goals cases store <;> simp [romBit, output, isROM]

theorem address_equation (profile : Profile) (store : Bool) (rom : Nat → BitVec 32)
    (args : Arguments) (aligned : address args % 4 = 0) :
    ((4 : ZMod profile.modulus) * (raw profile store rom args 74) - raw profile store rom args 57) = 0 := by
  have eqn := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (address_quarters args aligned)
  push_cast at eqn
  exact sub_eq_zero.mpr eqn

end Airbender.UnifiedReduced.Standard.Construction.Memory

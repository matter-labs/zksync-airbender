module
public import Proven.UnifiedReduced.Standard.Construction.Binary.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem odd_low (profile : Profile) (value : BitVec 32) :
    (profile.byteInv : ZMod profile.modulus) *
      (((value.toNat % 65536 : Nat) : ZMod profile.modulus) - (byte value 0).toNat) =
        ((byte value 1).toNat : ZMod profile.modulus) := by
  have pair := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (byte_pairs value).1
  push_cast at pair
  linear_combination profile.byteInv * pair + ((byte value 1).toNat : ZMod profile.modulus) * profile.byteInv_correct

theorem odd_high (profile : Profile) (value : BitVec 32) :
    (profile.byteInv : ZMod profile.modulus) *
      (((value.toNat / 65536 : Nat) : ZMod profile.modulus) - (byte value 2).toNat) =
        ((byte value 3).toNat : ZMod profile.modulus) := by
  have pair := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (byte_pairs value).2
  push_cast at pair
  linear_combination profile.byteInv * pair + ((byte value 3).toNat : ZMod profile.modulus) * profile.byteInv_correct

theorem source_byte (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (first : Bool) (i : Fin 4) :
    (Bytes.sourceByte profile first i).eval (Verification.environment (s.frame.apply (raw mode args))) =
      ((byte (if first then args.first else args.second) i).toNat : ZMod profile.modulus) := by
  cases first <;> fin_cases i
  all_goals first
    | rfl
    | dsimp [Bytes.sourceByte, Arithmetic.v, Arithmetic.mul, Arithmetic.sub, Arithmetic.add,
        Expression.eval, Verification.environment, Frame.apply, raw]
      simp only [Expression.eval, Frame.apply, raw, neg_one_mul]
      first
        | simpa only [sub_eq_add_neg] using odd_low profile args.first
        | simpa only [sub_eq_add_neg] using odd_low profile args.second
        | simpa only [sub_eq_add_neg] using odd_high profile args.first
        | simpa only [sub_eq_add_neg] using odd_high profile args.second

end Airbender.UnifiedReduced.Standard.Construction.Binary

module
public import Proven.UnifiedReduced.Standard.Construction.Shift.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Shift
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def shiftRow (key : Nat) : Vector Nat 10 :=
  let position := key / 65536
  let byte := key / 256 % 256
  let shift := key / 8 % 32
  let op := key % 8
  let value := Verification.shiftByteContribution position byte shift op
  #v[position,byte,shift,op,value.toNat % 256,value.toNat / 256 % 256,
    value.toNat / 65536 % 256,value.toNat / 16777216 % 256,0,9]

theorem select_shift (key : Fin 262144) :
    Verification.shiftBinopRow ⟨key.val + 262401, by have h := key.isLt; omega⟩ = shiftRow key.val := by
  dsimp only [Verification.shiftBinopRow]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  change shiftRow ((key.val + 262401) - 262401) = shiftRow key.val
  exact congrArg shiftRow (Nat.add_sub_cancel_right key.val 262401)

end Airbender.UnifiedReduced.Standard.Construction.Shift

module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Natural
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def zeroRow (key : Nat) : Vector Nat 10 := #v[key, if key = 0 then 1 else 0, 0,0,0,0,0,0,0,1]
def signRow (key : Nat) : Vector Nat 10 := #v[key, key / 32768, 0,0,0,0,0,0,0,5]
def cleanupRow (key : Nat) : Vector Nat 10 := #v[key, key / 2 % 2, key - key % 4, 0,0,0,0,0,0,2]
def conditionalRow (key : Nat) : Vector Nat 10 :=
  #v[key, Verification.conditionalValue (Setup.conditionalKey key), 0,0,0,0,0,0,0,51]

theorem zero_row (key : Fin 131072) :
    Setup.fixedRow ⟨key.val + 524545, by have h := key.isLt; omega⟩ = zeroRow key.val := by
  dsimp only [Setup.fixedRow]
  rw [dite_eq_right (by omega), ite_eq_left (by have h := key.isLt; omega)]
  change zeroRow ((key.val + 524545) - 524545) = zeroRow key.val
  exact congrArg zeroRow (Nat.add_sub_cancel_right key.val 524545)

theorem sign_row (key : Fin 65536) :
    Setup.fixedRow ⟨key.val + 655617, by have h := key.isLt; omega⟩ = signRow key.val := by
  dsimp only [Setup.fixedRow]
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by have h := key.isLt; omega)]
  change signRow ((key.val + 655617) - 655617) = signRow key.val
  exact congrArg signRow (Nat.add_sub_cancel_right key.val 655617)

theorem cleanup_row (key : Fin 65536) :
    Setup.fixedRow ⟨key.val + 721153, by have h := key.isLt; omega⟩ = cleanupRow key.val := by
  dsimp only [Setup.fixedRow]
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by have h := key.isLt; omega)]
  change cleanupRow ((key.val + 721153) - 721153) = cleanupRow key.val
  exact congrArg cleanupRow (Nat.add_sub_cancel_right key.val 721153)

theorem conditional_row (key : Fin 128) :
    Setup.fixedRow ⟨key.val + 786689, by have h := key.isLt; omega⟩ = conditionalRow key.val := by
  dsimp only [Setup.fixedRow]
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by have h := key.isLt; omega)]
  change conditionalRow ((key.val + 786689) - 786689) = conditionalRow key.val
  exact congrArg conditionalRow (Nat.add_sub_cancel_right key.val 786689)

end Airbender.UnifiedReduced.Standard.Construction.Comparison

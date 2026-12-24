module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.Equations
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def tuple (kind : Fin 4) (a b : BitVec 8) : Vector Nat 10 :=
  let value := (BitVec.ofNat 32 (a.toNat ^^^ b.toNat)).rotateRight (amount kind)
  #v[a.toNat,b.toNat,value.toNat % 256,value.toNat / 256 % 256,
    value.toNat / 65536 % 256,value.toNat / 16777216 % 256,0,0,0,47 + kind.val]

theorem fixed_rotate (key : Fin 262144) :
    Setup.fixedRow ⟨786817 + key.val, by have bound := key.isLt; omega⟩ = Setup.rotateRow key := by
  dsimp only [Setup.fixedRow]
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- The four rotated-byte outputs form an actual native fixed setup row. -/
theorem fixed_row (kind : Fin 4) (a b : BitVec 8) : ∃ i : Fin 1048961, tuple kind a b = Setup.fixedRow i := by
  have ha := a.isLt
  have hb := b.isLt
  have hk := kind.isLt
  let key : Fin 262144 := ⟨a.toNat * 256 + b.toNat + 65536 * kind.val, by omega⟩
  have low : key.val % 256 = b.toNat := by dsimp [key]; omega
  have middle : key.val / 256 % 256 = a.toNat := by dsimp [key]; omega
  have high : key.val / 65536 = kind.val := by dsimp [key]; omega
  refine ⟨⟨786817 + key.val, by have bound := key.isLt; omega⟩, ?_⟩
  rw [fixed_rotate]
  simp only [Setup.rotateRow, high, middle, low]
  rfl

end Airbender.UnifiedReduced.Standard.Construction.Rotate

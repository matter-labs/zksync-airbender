module
public import Proven.CircuitField
public import Proven.Arithmetic.Word

@[expose] public section
namespace Airbender.Trace.Construction.WordEncoding
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def word {p : Nat} (n : Nat) : Word :=
  ⟨((n % 65536 : Nat) : ZMod p).val, ((n / 65536 : Nat) : ZMod p).val⟩

theorem limbs {p : Nat} [CircuitField p] (n : Nat) (fits : n < 4294967296) :
    word (p := p) n = ⟨n % 65536, n / 65536⟩ := by
  have capacity : 65536 < p := lt_trans (by decide : 65536 < 2^30) CircuitField.limbCapacity
  have lo : n % 65536 < p := lt_trans (Nat.mod_lt n (by decide)) capacity
  have hi : n / 65536 < p := lt_trans
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)).mpr fits) capacity
  simp only [word, ZMod.val_natCast_of_lt lo, ZMod.val_natCast_of_lt hi]

theorem toBitVec {p : Nat} [CircuitField p] (n : Nat) (fits : n < 4294967296) :
    (word (p := p) n).toBitVec = BitVec.ofNat 32 n := by
  rw [limbs n fits]
  simp only [Word.toBitVec, Word.value, limbBase]
  exact congrArg (BitVec.ofNat 32) (Nat.mod_add_div n 65536)

theorem ofBitVec {p : Nat} [CircuitField p] (value : BitVec 32) :
    word (p := p) value.toNat = Word.ofBitVec value := by
  rw [limbs value.toNat value.isLt]
  rfl

end Airbender.Trace.Construction.WordEncoding

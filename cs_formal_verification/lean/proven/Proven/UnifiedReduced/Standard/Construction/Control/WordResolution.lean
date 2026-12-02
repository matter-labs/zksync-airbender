module
public import Proven.UnifiedReduced.Standard.Construction.Control.ResolutionTable
public import Human.Circuits.JumpBranchSlt.RVDecoder

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true

theorem signed_nat (a b : BitVec 32) :
    (a.toInt < b.toInt) ↔ if a.toNat < 2147483648 then b.toNat < 2147483648 ∧ a.toNat < b.toNat
      else b.toNat < 2147483648 ∨ a.toNat < b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

theorem word_resolution (cond : RV.Cond) (a b : BitVec 32) :
    resolve (JumpBranchSlt.Branch.rvFunct3 cond) (a.toNat / 65536 / 32768 == 1)
      (b.toNat / 65536 / 32768 == 1) (decide (a.toNat < b.toNat)) (a == b) =
      if cond.holds a b then 1 else 0 := by
  have signA : a.toNat / 65536 / 32768 = if a.toNat < 2147483648 then 0 else 1 := by
    have h := a.isLt
    split <;> omega
  have signB : b.toNat / 65536 / 32768 = if b.toNat < 2147483648 then 0 else 1 := by
    have h := b.isLt
    split <;> omega
  rw [signA, signB]
  cases cond
  all_goals by_cases apos : a.toNat < 2147483648
  all_goals by_cases bpos : b.toNat < 2147483648
  all_goals by_cases less : a.toNat < b.toNat
  all_goals simp [resolve, JumpBranchSlt.Branch.rvFunct3, RV.Cond.holds, BitVec.slt_eq_decide,
    BitVec.ult_eq_decide, signed_nat, apos, bpos, less]

end Airbender.UnifiedReduced.Standard.Construction.Control

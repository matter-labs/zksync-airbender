module
public import Proof.RV.Tactic
public import Proof.RV.Code.double

@[expose] public section

namespace RV

theorem double_impl : Implements .regular Code.double 16 (mapsA0 (2 * ·)) := by
  intro s hcall
  rv_start Code.double hcall
  rv_steps 9
  rv_ret
  refine ⟨by rv_regs, ?_, by rv_callee, by rv_frame⟩
  rv_regs
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul]
  omega

end RV

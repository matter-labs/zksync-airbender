import Proof.Equiv.ExecAlu
import Proof.Equiv.Walk

/-! `jump_to` on an aligned target (`SailME` peeled with the `me_run_*` lemmas of `ExecAlu.lean`). -/

open Sail Sail.ArchSem SailRV32 SailRV32.Functions Machine

namespace Proof.Equiv

variable {g : RV.RomGeometry}

theorem me_run_ite {α : Type} (c : Prop) [Decidable c] (A B : SailME α α) :
    PreSail.PreSailME.run (if c then A else B) = if c then PreSail.PreSailME.run A else PreSail.PreSailME.run B := by
  split <;> rfl

theorem bit0_of_aligned (t : BitVec 32) (ht : t.toNat % 4 = 0) : (Sail.BitVec.access t 0 == 0#1) = true := by
  have : t[0] = false := by
    rw [← BitVec.getLsbD_eq_getElem]; simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
  simp [Sail.BitVec.access, this]
theorem bit1_of_aligned (t : BitVec 32) (ht : t.toNat % 4 = 0) : bit_to_bool (Sail.BitVec.access t 1) = false := by
  have : t[1] = false := by
    rw [← BitVec.getLsbD_eq_getElem]; simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
  simp [Sail.BitVec.access, bit_to_bool, this]; rfl

theorem jump_to_run (σ : SailState) (t : BitVec 32) (ht : t.toNat % 4 = 0) :
    runSail (jump_to t) σ = .ok RETIRE_SUCCESS (σ.set .nextPC t) := by
  unfold jump_to SailME.run
  simp only [ext_control_check_pc, me_run_pure_bind, me_run_lift_bind, PreSail.sail_assert, bit0_of_aligned t ht,
    bit1_of_aligned t ht, ↓reduceIte, andM, me_bind_assoc, toBool, Bool.false_eq_true, set_next_pc, me_run_pure,
    Proof.runF_bind, Proof.runF_writeReg, Proof.runF_pure]
  rw [show runSail (FreeM.pure () : SailM Unit) σ = .ok () σ from rfl]

end Proof.Equiv

import Proof.Equiv.RunLemmas

/-! Sail's `execute` on our control-flow instructions (branches, JAL, JALR): same target, same link value. -/

open Sail SailRV32 SailRV32.Functions Machine

namespace Proof.Equiv

variable {g : RV.RomGeometry} {next : BitVec 32}

theorem sext_n {n : Nat} (x : BitVec n) (hn : 0 < n) (h32 : n ≤ 32) :
    sign_extend (m := 32) ((x.signExtend 32).extractLsb' 0 n) = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [sign_extend, Sail.BitVec.signExtend, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb']
  by_cases h : j < n <;> simp [h, hj, BitVec.msb_eq_getLsbD_last, BitVec.getMsbD_eq_getLsbD]
  rw [show 31 - (32 - n) = n - 1 by omega]
  simp [hn, h32, show n - 1 < n by omega, show n - 1 < 32 by omega, BitVec.getElem_signExtend]

theorem blt_eq (a b : BitVec 32) : zopz0zI_s a b = a.slt b := by simp [zopz0zI_s, BitVec.slt]
theorem bge_eq (a b : BitVec 32) : zopz0zKzJ_s a b = !a.slt b := by
  by_cases h : a.toInt < b.toInt <;> simp [zopz0zKzJ_s, BitVec.slt, h]; omega
theorem bltu_eq (a b : BitVec 32) : zopz0zI_u a b = a.ult b := by simp [zopz0zI_u, BitVec.toNatInt, BitVec.ult]
theorem bgeu_eq (a b : BitVec 32) : zopz0zKzJ_u a b = !a.ult b := by
  by_cases h : a.toNat < b.toNat <;> simp [zopz0zKzJ_u, BitVec.toNatInt, BitVec.ult, h]; omega

theorem exec_branch (σ : SailState) (c : RV.Cond) (rs1 rs2 : BitVec 5) (x : BitVec 13)
    (hal : c.holds (xget σ rs1) (xget σ rs2) = true → (σ.regs .PC + x.signExtend 32).toNat % 4 = 0) :
    runSail (Airbender.execute next (Airbender.toSail (.branch c rs1 rs2 (x.signExtend 32)))) σ =
      if c.holds (xget σ rs1) (xget σ rs2) then .ok RETIRE_SUCCESS (σ.set .nextPC (σ.regs .PC + x.signExtend 32))
      else .ok RETIRE_SUCCESS σ := by
  have hx := sext_n x (by decide) (by decide)
  cases c
  all_goals simp only [Airbender.toSail, Airbender.sailBranchOp, Airbender.execute.eq_def, execute,
    execute_Make_instruction_B, Proof.runF_bind, rX_run, Proof.runF_pure, blt_eq, bge_eq, bltu_eq, bgeu_eq,
    RV.Cond.holds] at hal ⊢
  all_goals (split <;> rename_i hc <;> simp only [hc, ↓reduceIte])
  all_goals first
    | (rw [Proof.runF_bind, Proof.runF_readReg]; simp only [hx]; exact jump_to_run σ _ (hal hc))
    | (rw [Proof.runF_pure]; simp)

theorem exec_jal (σ : SailState) (rd : BitVec 5) (x : BitVec 21)
    (hal : (σ.regs .PC + x.signExtend 32).toNat % 4 = 0) :
    runSail (Airbender.execute next (Airbender.toSail (.jal rd (x.signExtend 32)))) σ =
      .ok RETIRE_SUCCESS (xset (σ.set .nextPC (σ.regs .PC + x.signExtend 32)) rd (σ.regs .nextPC)) := by
  have hx := sext_n x (by decide) (by decide)
  simp only [Airbender.toSail, Airbender.execute.eq_def, execute, execute_Make_instruction_J, Proof.runF_bind,
    get_next_pc, hx]
  rw [Proof.runF_readReg]; dsimp only
  rw [Proof.runF_readReg]; dsimp only
  rw [jump_to_run σ _ hal]; dsimp only
  simp only [RETIRE_SUCCESS, Proof.runF_bind, wX_run, Proof.runF_pure]

theorem clear_bit0 (t : BitVec 32) : BitVec.update t 0 0#1 = t &&& ~~~1 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.update, Sail.BitVec.updateSubrange']
  interval_cases j <;> simp

theorem exec_jalr (σ : SailState) (hs : Airbender.Configured g σ) (rd rs1 : BitVec 5) (x : BitVec 12)
    (hal : ((xget σ rs1 + x.signExtend 32) &&& ~~~1).toNat % 4 = 0) :
    runSail (Airbender.execute next (Airbender.toSail (.jalr rd rs1 (x.signExtend 32)))) σ =
      .ok RETIRE_SUCCESS (xset (σ.set .nextPC ((xget σ rs1 + x.signExtend 32) &&& ~~~1)) rd (σ.regs .nextPC)) := by
  have hx := sext_n x (by decide) (by decide)
  have hz : ∀ v, runSail (currentlyEnabled .Ext_Zicfilp) (σ.set .nextPC v) = .ok false (σ.set .nextPC v) :=
    fun v => oracle_run (sys_set hs .nextPC v rfl) _ _ (by decide +kernel)
  simp only [Airbender.toSail, Airbender.execute.eq_def, execute, execute_Make_instruction_J, Proof.runF_bind,
    get_next_pc, rX_run, hx, clear_bit0, Proof.runF_pure]
  rw [Proof.runF_readReg]; dsimp only
  rw [jump_to_run σ _ hal]; dsimp only
  simp only [RETIRE_SUCCESS, Proof.runF_bind, update_elp_state, hz, Bool.false_eq_true, ↓reduceIte, wX_run,
    Proof.runF_pure]

end Proof.Equiv

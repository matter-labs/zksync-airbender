import Proof.Equiv.StepJump
import Proof.Equiv.ExecLoad
import Proof.RV.Step

/-! Our step = an Airbender step, for loads and stores. -/

open Sail SailRV32 SailRV32.Functions Machine

namespace Proof.Equiv
set_option maxHeartbeats 400000

variable {g : RV.RomGeometry} {s t : RV.State g} {σ : SailState} {next : BitVec 32}

/-- The loaded value, Sail's way = ours. -/
theorem load_val (σm : Nat → BitVec 8) (sm : BitVec 32 → BitVec 8) (hm : ∀ b : BitVec 32, σm b.toNat = sm b)
    (a : BitVec 32) (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4) (h : a.toNat + n ≤ 2 ^ 32) (sg : Bool) :
    extend_value (!sg) (readBytes σm a.toNat n) =
      if sg then ((RV.read sm a n).setWidth (8 * n)).signExtend 32 else RV.read sm a n := by
  rcases hn with rfl | rfl | rfl
  all_goals
    first | rw [read_eq1 σm sm hm a h] | rw [read_eq2 σm sm hm a h] | rw [read_eq4 σm sm hm a h]
    cases sg <;> simp [extend_value, zero_extend, sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend]

theorem ram_end_le : RV.RAM_END ≤ 2 ^ 32 := by decide

theorem kind_load (h : Airbender.AgreeSail s σ) (ha : (σ.regs .PC).toNat % 4 = 0)
    (h2 : (σ.regs .PC).toNat + 4 ≤ Airbender.RAM_START g) (n : Nat) (sg : Bool) (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (rd rs1 : BitVec 5) (x : BitVec 12)
    (hdec : RV.decode (readBytes σ.mem (σ.regs .PC).toNat 4) = some (.load n sg rd rs1 (x.signExtend 32)))
    (ht : RV.exec s (.load n sg rd rs1 (x.signExtend 32)) = some t) :
    ∃ σ', stepSail next σ = some (σ', false) ∧ Airbender.AgreeSail t σ' := by
  simp only [RV.exec] at ht
  by_cases hz : rd = 0
  · subst hz
    rw [ite_eq_left rfl, Option.some.injEq] at ht; subst ht
    exact step_next h ha h2 _ hdec (exec_load_x0 _ rs1 _ n sg)
  · rw [ite_eq_right hz] at ht
    by_cases hc : RV.aligned (s.getReg rs1 + x.signExtend 32) n ∧ RV.readable (s.getReg rs1 + x.signExtend 32) n
    case neg => rw [ite_eq_right hc] at ht; cases ht
    rw [ite_eq_left hc, Option.some.injEq] at ht; subst ht
    obtain ⟨hal, hrd⟩ := hc
    have hx : xget (σ.set .nextPC (σ.regs .PC + 4)) rs1 = s.getReg rs1 := by rw [xget_set_nextPC, agree_xget h]
    have e := exec_load (next := next) (σ.set .nextPC (σ.regs .PC + 4)) (sys_set h.1 .nextPC _ rfl) rd rs1 x n sg hn hz
      (by rw [hx]; exact hal) (by rw [hx]; exact hrd)
    rw [hx] at e
    have hv : extend_value (!sg) (readBytes (σ.set .nextPC (σ.regs .PC + 4)).mem (s.getReg rs1 + x.signExtend 32).toNat n)
        = _ := load_val σ.mem s.loadView h.2.2.2 _ n hn (by have := ram_end_le; simp only [RV.readable] at hrd; omega) sg
    rw [hv] at e
    exact step_write h ha h2 _ hdec rd _ e

theorem kind_store (h : Airbender.AgreeSail s σ) (ha : (σ.regs .PC).toNat % 4 = 0)
    (h2 : (σ.regs .PC).toNat + 4 ≤ Airbender.RAM_START g) (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (rs2 rs1 : BitVec 5) (x : BitVec 12)
    (hdec : RV.decode (readBytes σ.mem (σ.regs .PC).toNat 4) = some (.store n rs2 rs1 (x.signExtend 32)))
    (ht : RV.exec s (.store n rs2 rs1 (x.signExtend 32)) = some t) :
    ∃ σ', stepSail next σ = some (σ', false) ∧ Airbender.AgreeSail t σ' := by
  simp only [RV.exec] at ht
  by_cases hc : RV.aligned (s.getReg rs1 + x.signExtend 32) n ∧ RV.writable g (s.getReg rs1 + x.signExtend 32) n
  case neg => rw [ite_eq_right hc] at ht; cases ht
  rw [ite_eq_left hc, Option.some.injEq] at ht; subst ht
  obtain ⟨hal, hw1, hw2⟩ := hc
  have hx : xget (σ.set .nextPC (σ.regs .PC + 4)) rs1 = s.getReg rs1 := by rw [xget_set_nextPC, agree_xget h]
  have hx2 : xget (σ.set .nextPC (σ.regs .PC + 4)) rs2 = s.getReg rs2 := by rw [xget_set_nextPC, agree_xget h]
  have e := exec_store (next := next) (σ.set .nextPC (σ.regs .PC + 4)) (sys_set h.1 .nextPC _ rfl) rs2 rs1 x n hn
    (by rw [hx]; exact hal) (by rw [hx]; exact hw1) (by rw [hx]; exact hw2)
  rw [hx, hx2] at e
  have hpcs : σ.regs .PC = s.pc := h.2.1
  refine step_agree h ha h2 _ hdec _ e (sys_of_regs (sys_set h.1 .nextPC _ rfl) rfl) ?_ ?_ ?_ ?_
  · show (σ.set .nextPC (σ.regs .PC + 4)).regs .nextPC = s.pc + 4
    rw [set_regs_self, hpcs]
  · show (s.pc + 4).toNat % 4 = 0
    rw [← hpcs]; exact pc4_aligned _ ha h2
  · intro j
    change xget (σ.set .nextPC (σ.regs .PC + 4)) j = s.getReg j
    rw [xget_set_nextPC, agree_xget h]
  · intro a
    show writeBytes σ.mem _ n _ a.toNat = (s.store (s.getReg rs1 + x.signExtend 32) (s.getReg rs2) n).loadView a
    have := ram_end_le
    simp only [RV.RAM_END] at hw2 this
    rw [RV.store_loadView _ _ _ _ hw1 (by omega)]
    rcases hn with rfl | rfl | rfl
    · exact write_eq1 σ.mem s.loadView h.2.2.2 _ _ (by omega) a
    · exact write_eq2 σ.mem s.loadView h.2.2.2 _ _ (by omega) a
    · exact write_eq4 σ.mem s.loadView h.2.2.2 _ _ (by omega) a

end Proof.Equiv

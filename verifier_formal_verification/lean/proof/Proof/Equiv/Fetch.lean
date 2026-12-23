import Proof.Equiv.ExecStore

/-! Sail's `fetch` on Airbender: at a 4-byte aligned PC in ROM, fetch returns the 4 bytes at PC (compressed
instructions are off); state unchanged. -/

open Sail SailRV32 SailRV32.Functions Machine

namespace Proof.Equiv
set_option maxHeartbeats 400000

variable {g : RV.RomGeometry}
set_option maxRecDepth 1000000

theorem mem_read_fetch_rom2 (σ : SailState) (hs : Airbender.Configured g σ) (a : BitVec 32) (ha : a.toNat % 2 = 0)
    (h2 : a.toNat + 2 ≤ Airbender.RAM_START g) :
    runSail (mem_read (.InstructionFetch ()) .PBMT_PMA .Machine (.Physaddr (zero_extend a)) 2 false false false) σ =
      .ok (.Ok (readBytes σ.mem a.toNat 2)) σ := by
  have hw : (2 = 1 ∨ 2 = 2 ∨ 2 = 4) := by decide
  sail_run hs using mem_side with [pmp_check_machine, mmio_readable_false, pma_rom_fetch] stepwise
  dsimp only [Sail.ArchSem.Mem_request.toArchSem, MemoryOpResult_drop_meta]
  eval_closed
  simp only [phys_addr_toNat, roundtrip2, BitVec.setWidth_eq, update_full16]

theorem access_low (a : BitVec 32) (h : a.toNat % 4 = 0) : BitVec.access a 0 = 0#1 ∧ BitVec.access a 1 = 0#1 := by
  have h0 : a.toNat.testBit 0 = false := by simp [Nat.testBit_zero]; omega
  have h1 : a.toNat.testBit 1 = false := by
    rw [show (1 : Nat) = 0 + 1 from rfl, Nat.testBit_succ, Nat.testBit_zero]; simp; omega
  rw [BitVec.testBit_toNat] at h0 h1
  simp [BitVec.access, BitVec.getLsbD_eq_getElem] at h0 h1 ⊢
  simp [h0, h1]

/-- Compressed instructions are off (`Ext_Zca`): no halfword is one. -/
theorem isRVC_false (σ : SailState) (hs : Airbender.Configured g σ) (h : BitVec 16) :
    runSail (isRVC h) σ = .ok false σ := by
  have hz : runSail (currentlyEnabled .Ext_Zca) σ = .ok false σ := oracle_run hs _ _ (by decide +kernel)
  unfold isRVC
  rw [andM_pure]
  split
  · exact hz
  · rfl

theorem append_toNat {m n : Nat} (high : BitVec m) (low : BitVec n) :
    (high.append low).toNat = high.toNat * 2 ^ n + low.toNat := by
  change (high ++ low).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

/-- Two little-endian halfwords are the word. -/
theorem readBytes_halves (mem : Nat → BitVec 8) (a : Nat) :
    ((readBytes mem (a + 2) 2).append (readBytes mem a 2)).toNat = (readBytes mem a 4).toNat := by
  rw [append_toNat]
  simp only [readBytes, append_toNat, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- `Ziccif` is off: Sail fetches the word as two halfwords, PC then PC + 2. -/
theorem fetch_rom (σ : SailState) (hs : Airbender.Configured g σ) (ha : (σ.regs .PC).toNat % 4 = 0)
    (h2 : (σ.regs .PC).toNat + 4 ≤ Airbender.RAM_START g) :
    runSail (fetch ()) σ = .ok (.F_Base (readBytes σ.mem (σ.regs .PC).toNat 4)) σ := by
  have ⟨hb0, hb1⟩ := access_low _ ha
  have hnext : (BitVec.addInt (σ.regs .PC) 2).toNat = (σ.regs .PC).toNat + 2 := by
    have := (σ.regs .PC).isLt
    rw [show BitVec.addInt (σ.regs .PC) 2 = σ.regs .PC + 2#32 from rfl, BitVec.toNat_add]
    simp; omega
  have hlow : (σ.regs .PC).toNat % 2 = 0 := by omega
  have hlowEnd : (σ.regs .PC).toNat + 2 ≤ Airbender.RAM_START g := by omega
  have hhigh : (BitVec.addInt (σ.regs .PC) 2).toNat % 2 = 0 := by omega
  have hhighEnd : (BitVec.addInt (σ.regs .PC) 2).toNat + 2 ≤ Airbender.RAM_START g := by omega
  sail_run hs using mem_side with [translate_fetch, mem_read_fetch_rom2, isRVC_false] stepwise
  rw [hnext]
  simp only [BitVec.setWidth_eq]
  exact congrArg (fun word => EStateM.Result.ok (FetchResult.F_Base word) σ)
    (BitVec.eq_of_toNat_eq (readBytes_halves σ.mem _))

end Proof.Equiv

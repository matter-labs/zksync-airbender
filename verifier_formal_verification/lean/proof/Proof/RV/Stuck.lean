module
public import Proof.RV.Halt
public import Proof.RV.Input
public import Proof.RV.CopyRun
public import Machine.Theorems

@[expose] public section

/-! A run that gets stuck never reached the halt loop (which runs forever): what "the program fails" means. -/

namespace RV

/-- `T` is at `zksync_os_finish_error`'s `csrrw x0, cycle, x0`: no next state (Airbender cannot prove the run). -/
def AtFinishError (T : State .regular) : Prop :=
  T.pc.toNat % 4 = 0 ∧ T.pc.toNat + 4 ≤ ROM_END .regular ∧ read T.rom T.pc 4 = 0xc0001073#32

theorem AtFinishError.step_none {T : State .regular} (h : AtFinishError T) : step T = none := by
  rw [step_fetch T _ h.1 h.2.1 h.2.2, show decode 0xc0001073#32 = none by decide +kernel]; rfl

/-- A run that gets stuck (at `T`) never was at the halt loop at `H`. -/
theorem stuck_never_halts (s T : State .regular) (m : Nat) (h : run m s = some T) (hT : step T = none) (H : Word)
    (hal : H.toNat % 4 = 0) (hrom : H.toNat + 4 ≤ ROM_END .regular) (hw : read s.rom H 4 = 0x0000006f#32) :
    ∀ n F, run n s = some F → F.pc ≠ H := by
  intro n F hF hpc
  have hwF : read F.rom F.pc 4 = 0x0000006f#32 := by rw [hpc, run_rom hF]; exact hw
  by_cases hnm : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [run_add, hF, Option.bind_some] at h
    obtain ⟨F', hF', -⟩ := halt_forever F (by rw [hpc]; exact hal) (by rw [hpc]; exact hrom) hwF (k + 1)
    rw [run_add, h, Option.bind_some, run_succ, hT] at hF'
    cases hF'
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le hnm)
    rw [hk, show m + k + 1 = m + (k + 1) by omega, run_add, h, Option.bind_some, run_succ, hT] at hF
    cases hF

/-- With a wrong Fiat–Shamir claim the program ends at `zksync_os_finish_error` (for the Sail-side transfer). -/
def StuckOnBadClaim (bytes : Array (BitVec 8)) : Prop :=
  ∀ (start : State .regular) (x y0 y1 y2 y3 v0 v1 v2 v3 : Word) (root : Vector Word 8) (path : List Spec.MerkleStep)
    (rest : List Word), Assumptions bytes start x y0 y1 y2 y3 v0 v1 v2 v3 root path rest →
    ¬ (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path) →
    ∃ m W, run m start = some W ∧ AtFinishError W

end RV

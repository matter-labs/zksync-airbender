module
public import Slop.RV.Main.Run
public import Slop.RV.InitMop
public import Slop.RV.Ext4PolyMop
public import Slop.RV.MulAddMop
public import Slop.RV.LinkMop
public import Slop.RV.Merkle.StepMop
public import Slop.RV.Code.merkle_check
public import Slop.RV.Code.main_mop
public import Slop.RV.Code.fs_check_mop
public import Slop.RV.Stuck
public import Slop.RV.NonVacuous

@[expose] public section

/-! The final theorem for the `mop` image: link check (image bytes = the code and tables the proofs use), then the
whole program (`main_run`); a wrong claim: the run gets stuck, so it never halts (`stuck_never_halts`). -/

namespace RV
open Spec

set_option maxHeartbeats 400000 in
set_option maxRecDepth 1000000 in
theorem program_correct_mop_run (s : State) (x y0 y1 y2 y3 v0 v1 v2 v3 : Word) (root : Vector Word 8)
    (path : List MerkleStep) (rest : List Word) (hpc : s.pc = 0)
    (himg : ImageLoaded ImageMop.bytes s) (hram : RamZero s)
    (hin : s.input = x :: y0 :: y1 :: y2 :: y3 :: v0 :: v1 :: v2 :: v3 :: (pathInput root path ++ rest))
    (hd : path.length ≤ 32) (hxP : x.toNat ≤ P)
    (hy0p : y0.toNat < BabyBearP) (hy1p : y1.toNat < BabyBearP) (hy2p : y2.toNat < BabyBearP)
    (hy3p : y3.toNat < BabyBearP) :
    read s.mem (BitVec.ofNat 32 ImageMop.halt) 4 = 0x0000006f#32 ∧
    (claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ pathOK #v[x, y0, y1, y2, y3] root path →
    ∃ m W, run m s = some W ∧ W.pc = BitVec.ofNat 32 ImageMop.halt ∧
      W.getReg 10#5 = combine x ∧ (W.getReg 11#5).toNat ≤ P ∧
      ((W.getReg 11#5).toNat : ZMod P) = poly (x.toNat : ZMod P) ∧
      (∀ i : Reg, 12 ≤ i.toNat → i.toNat ≤ 15 → (W.getReg i).toNat < BabyBearP) ∧
      ofLimbs (bb (W.getReg 12)) (bb (W.getReg 13)) (bb (W.getReg 14)) (bb (W.getReg 15)) =
        poly4 (ofLimbs (bb y0) (bb y1) (bb y2) (bb y3)) ∧
      W.getReg 16 = (blake5 #v[x, y0, y1, y2, y3])[0] ∧ W.getReg 17 = (blake5 #v[x, y0, y1, y2, y3])[1] ∧
      (∀ i : Reg, 18 ≤ i.toNat → i.toNat ≤ 25 → W.getReg i = 0) ∧
      (∀ b : Word, b.toNat < ROM_END → W.mem b = s.mem b)) ∧
    (¬ (claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ pathOK #v[x, y0, y1, y2, y3] root path) →
      ∃ m W, run m s = some W ∧ AtFinishError W) := by
  have hs : ImageMop.bytes.size < 2 ^ 32 := lt_of_le_of_lt fits_mop (by decide)
  have cStart := codeAt_of_linked himg hs linked_mop 0 rfl
  have cMain := codeAt_of_linked himg hs linked_mop 1 rfl
  have cInit := codeAt_of_linked himg hs linked_mop 18 rfl
  have cMemcpy := codeAt_of_linked himg hs linked_mop 19 rfl
  have cComb := codeAt_of_linked himg hs linked_mop 12 rfl
  have cInc := codeAt_of_linked himg hs linked_mop 14 rfl
  have cDbl := codeAt_of_linked himg hs linked_mop 13 rfl
  have cPoly := codeAt_of_linked himg hs linked_mop 9 rfl
  have cMul := codeAt_of_linked himg hs linked_mop 8 rfl
  have cAdd := codeAt_of_linked himg hs linked_mop 7 rfl
  have cEP := codeAt_of_linked himg hs linked_mop 5 rfl
  have cHor := codeAt_of_linked himg hs linked_mop 3 rfl
  have cMA := codeAt_of_linked himg hs linked_mop 4 rfl
  have cBl := codeAt_of_linked himg hs linked_mop 2 rfl
  have cFin := codeAt_of_linked himg hs linked_mop 16 rfl
  have cExt := codeAt_of_linked himg hs linked_mop 17 rfl
  have cFs := codeAt_of_linked himg hs linked_mop 6 rfl
  have cErr := codeAt_of_linked himg hs linked_mop 15 rfl
  have cMc := codeAt_of_linked himg hs linked_mop 10 rfl
  have cMs := codeAt_of_linked himg hs linked_mop 11 rfl
  have cCoef := codeAt_of_linked himg hs linked_mop 20 rfl
  have cCoef4 := codeAt_of_linked himg hs linked_mop 21 rfl
  simp only [BitVec.ofNat_eq_ofNat] at *
  have H := main_run s Code.main_mop Code.init_mop Code.ext4_poly_mop Code.blake2s_compress_mop
      [(0x3a0#32 + 4294966932#32, Code.ext4_horner), (0x3a0#32 + 4294966932#32 + 168#32, Code.ext4_mul_add_mop)] 112
      Code.fs_check_mop 0xc20#32 0x9ec#32 0x694#32 0x3a0#32 0x1c0#32 0xafc#32 0x460#32
      0xae4#32 0x26d8#32 x y0 y1 y2 y3 v0 v1 v2 v3
      (init_run_mop 0xc20#32 (by decide) (by decide)) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
      (ext4_poly_mop_impl 0x3a0#32 (by decide) (by decide)) (by decide +kernel) (by decide) (by decide)
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h <;> subst h <;> decide +kernel)
      (main_blake_deleg Code.main_mop 0x1c0#32 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) _
        rfl (by decide +kernel))
      (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      0x710#32 Code.merkle_step_mop [(0x710#32 + 0x1bc#32 + 284#32 + 0xFFFFF7D8#32, Code.blake2s_compress_mop)] 16 128 196
      (merkle_step_mop_impl (0x710#32 + 0x1bc#32) (by decide +kernel)) (by decide) (by decide) (by decide +kernel)
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      hpc cStart cMain cInit cMemcpy cComb cInc cDbl cPoly cMul cAdd cCoef cCoef4 cEP
      (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h | h <;> subst h
        · exact cHor
        · exact cMA)
      cBl cFin cExt cFs cErr cMc cErr cMs
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact cBl)
      root path hd hram rest hin hxP hy0p hy1p hy2p hy3p
  have hhalt : read s.mem (BitVec.ofNat 32 ImageMop.halt) 4 = 0x0000006f#32 := by
    have := cExt 32 (by decide)
    simpa [Code.finish_success_extended, ImageMop.halt, BitVec.ofNat_eq_ofNat] using this
  refine ⟨hhalt, fun hc => ?_, H.2⟩
  obtain ⟨m, W, hrun, hpcW, rest'⟩ := H.1 hc
  exact ⟨m, W, hrun, by rw [hpcW]; rfl, rest'⟩

set_option maxRecDepth 100000 in
/-- Airbender's decoder accepts the image (no delegation runs of other lengths). -/
theorem accepted_mop : Accepted ImageMop.bytes := by decide +kernel

set_option maxHeartbeats 400000 in
theorem program_correct_mop : ProgramCorrectMop := by
  refine ⟨accepted_mop, ?_, nonvacuous_of _ fits_mop⟩
  intro s x y0 y1 y2 y3 v0 v1 v2 v3 root path rest ⟨hpc, himg, hram, hin, hd, hxP, hy0p, hy1p, hy2p, hy3p⟩
  obtain ⟨hhalt, hok, hbad⟩ := program_correct_mop_run s x y0 y1 y2 y3 v0 v1 v2 v3 root path rest hpc himg hram hin hd
    hxP hy0p hy1p hy2p hy3p
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨m, W, hrun, hpcW, r10, r11, r11', r12, rl, r16, r17, rz, hromW⟩ := hok hc
    refine ⟨m, W, hrun, hpcW, r10, r11, r11', r12, rl, r16, r17, rz, ?_⟩
    refine halt_forever W (by rw [hpcW]; decide) (by rw [hpcW]; decide) ?_
    rw [hpcW, read_congr _ s.mem _ 4 (fun j hj => hromW _ (by simp only [ROM_END, ImageMop.halt]; bv_omega))]
    exact hhalt
  · obtain ⟨m, W, hrun, hst⟩ := hbad hc
    exact stuck_never_halts s W m hrun hst.step_none _ (by decide) (by decide) hhalt

/-- With a wrong claim or path the run ends at `zksync_os_finish_error`. -/
theorem program_correct_mop_stuck : StuckOnBadClaim ImageMop.bytes :=
  fun s x y0 y1 y2 y3 v0 v1 v2 v3 root path rest ⟨hpc, himg, hram, hin, hd, hxP, hy0p, hy1p, hy2p, hy3p⟩ hc =>
    (program_correct_mop_run s x y0 y1 y2 y3 v0 v1 v2 v3 root path rest hpc himg hram hin hd hxP hy0p hy1p hy2p hy3p).2.2 hc

end RV

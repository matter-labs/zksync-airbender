module
public import Machine.Call
public import Machine.Spec
public import Machine.SpecPoly
public import Machine.SpecExt4
public import Image
public import ImageMop
public import Machine.SpecBlake
public import Machine.SpecFS
public import Machine.SpecMerkle

@[expose] public section

/-! # The final theorems (statements only)

The proofs are `RV.program_correct` and `RV.program_correct_mop` in `proof/Proof/RV/FinalPlain.lean` and
`proof/Proof/RV/FinalMop.lean`; `verify.sh` checks that they prove exactly `RV.ProgramCorrect` and
`RV.ProgramCorrectMop` and use only Lean's standard axioms.

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace RV
open ABI

variable {g : RomGeometry}

/-- A flat binary (such as `demo/build/app.bin` = `Image.bytes`: the code, then the `.rodata` load image) is the ROM
image from address 0. -/
def ImageLoaded (bytes : Array (BitVec 8)) (s : State g) : Prop :=
  ∀ i (h : i < bytes.size), s.rom (BitVec.ofNat 32 i) = bytes[i]

/-- RAM is zero, as Airbender guarantees at start (the shadow RAM below `ROM_END` is arbitrary). -/
def RamZero (s : State g) : Prop := ∀ addr : Word, ROM_END g ≤ addr.toNat → addr.toNat < RAM_END → s.mem addr = 0

/-- A register value as a BabyBear element. -/
def bb (w : Word) : Spec.F := w.toNat

/-- What the final theorem assumes of the start and the input: booted at address 0 (registers arbitrary) with the image
`bytes` loaded and RAM zero, the input (CSR `0x7c0`) starting with a Mersenne31 element `x` (`x ≤ P`), a BabyBear Ext4
element `y` (4 canonical limbs, `< BabyBearP`), the prover's Fiat–Shamir claim `v` (4 words, `Machine/SpecFS.lean`) and
a Merkle path to a root (`pathInput`, `Machine/SpecMerkle.lean`; its depth is one input word, so it has fewer than 2^32
levels; deeper than 32 is a wrong path, see `pathOK`). -/
def Assumptions (bytes : Array (BitVec 8)) (start : State g) (x y0 y1 y2 y3 v0 v1 v2 v3 : Word) (root : Vector Word 8)
    (path : List Spec.MerkleStep) (rest : List Word) : Prop :=
  start.pc = 0 ∧ ImageLoaded bytes start ∧ RamZero start ∧
  start.input = x :: y0 :: y1 :: y2 :: y3 :: v0 :: v1 :: v2 :: v3 :: (Spec.pathInput root path ++ rest) ∧
  path.length < 2 ^ 32 ∧ x.toNat ≤ Spec.P ∧
  y0.toNat < BabyBearP ∧ y1.toNat < BabyBearP ∧ y2.toNat < BabyBearP ∧ y3.toNat < BabyBearP

/-- Under the `Assumptions`: if the claim and the path are right (`claimOK`; `pathOK`: at most 32 levels, leading to the
root), the program reaches its final self-jump `halt` with
* `a0 = combine x`, `a1 = poly x` in the Mersenne31 field (as a `u32 ≤ P`, Airbender's representation),
* `a2 … a5` (`x12 … x15`) the limbs of `poly4 y` in BabyBear's Ext4 (canonical),
* `a6, a7` (`x16, x17`) the first two words of the Blake2s (7 rounds) digest of the five input words,
* the other output registers `x18 … x25` zero (riscv_common's 16-word output convention),
and stays there: any number of further steps keeps the PC at `halt` and every register unchanged (Airbender reads
the outputs some steps later); if the claim or the path is wrong, the run gets stuck (it reaches a state with no next
step: the program fails, Airbender cannot prove it) and no run ever reaches `halt`. For the image `bytes` with its
final self-jump at `halt`, on the machine with ROM geometry `g`. -/
def ProgramCorrectOf (g : RomGeometry) (bytes : Array (BitVec 8)) (halt : Nat) : Prop :=
  ∀ (start : State g) (x y0 y1 y2 y3 v0 v1 v2 v3 : Word) (root : Vector Word 8) (path : List Spec.MerkleStep)
    (rest : List Word), Assumptions bytes start x y0 y1 y2 y3 v0 v1 v2 v3 root path rest →
    (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path →
    ∃ numSteps final, run numSteps start = some final ∧ final.pc = BitVec.ofNat 32 halt ∧
      final.getReg a0 = Spec.combine x ∧
      (final.getReg a1).toNat ≤ Spec.P ∧
      ((final.getReg a1).toNat : ZMod Spec.P) = Spec.poly (x.toNat : ZMod Spec.P) ∧
      (∀ i : Reg, 12 ≤ i.toNat → i.toNat ≤ 15 → (final.getReg i).toNat < BabyBearP) ∧
      Spec.ofLimbs (bb (final.getReg 12)) (bb (final.getReg 13)) (bb (final.getReg 14)) (bb (final.getReg 15)) =
        Spec.poly4 (Spec.ofLimbs (bb y0) (bb y1) (bb y2) (bb y3)) ∧
      final.getReg 16 = (Spec.blake5 #v[x, y0, y1, y2, y3])[0] ∧
      final.getReg 17 = (Spec.blake5 #v[x, y0, y1, y2, y3])[1] ∧
      (∀ i : Reg, 18 ≤ i.toNat → i.toNat ≤ 25 → final.getReg i = 0) ∧
      ∀ moreSteps, ∃ later, run moreSteps final = some later ∧ later.pc = final.pc ∧
        ∀ i, later.getReg i = final.getReg i) ∧
    (¬ (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path) →
      (∃ numSteps final, run numSteps start = some final ∧ step final = none) ∧
      ∀ numSteps final, run numSteps start = some final → final.pc ≠ BitVec.ofNat 32 halt)

/-- `ProgramCorrectOf` is not vacuous: some start and input meet its `Assumptions` with a right claim and path, and
some with a wrong one, so both of its conclusions are about real runs. -/
def NonVacuousOf (g : RomGeometry) (bytes : Array (BitVec 8)) : Prop :=
  (∃ (start : State g) (x y0 y1 y2 y3 v0 v1 v2 v3 : Word) (root : Vector Word 8) (path : List Spec.MerkleStep)
    (rest : List Word), Assumptions bytes start x y0 y1 y2 y3 v0 v1 v2 v3 root path rest ∧
      (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path)) ∧
  (∃ (start : State g) (x y0 y1 y2 y3 v0 v1 v2 v3 : Word) (root : Vector Word 8) (path : List Spec.MerkleStep)
    (rest : List Word), Assumptions bytes start x y0 y1 y2 y3 v0 v1 v2 v3 root path rest ∧
      ¬ (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path))

/-- The final theorem for the plain-Rust image (`demo/build/app.bin`, `lean/generated/verifier-binaries/Image.lean`, a
regular build: 2^22-byte ROM): Airbender's decoder accepts it (`Accepted`, `Machine/Delegations.lean`), it is correct,
and that is not vacuous. -/
def ProgramCorrect : Prop :=
  Accepted Image.bytes ∧ ProgramCorrectOf .regular Image.bytes Image.halt ∧ NonVacuousOf .regular Image.bytes

/-- The final theorem for the field-opcode image (`demo/build/app_mop.bin`,
`lean/generated/verifier-binaries/ImageMop.lean`: field opcodes and the Blake2s delegation; a regular build). -/
def ProgramCorrectMop : Prop :=
  Accepted ImageMop.bytes ∧ ProgramCorrectOf .regular ImageMop.bytes ImageMop.halt ∧
    NonVacuousOf .regular ImageMop.bytes

end RV

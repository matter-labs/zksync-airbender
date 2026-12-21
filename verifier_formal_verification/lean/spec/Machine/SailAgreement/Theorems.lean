import Machine.SailAgreement.Airbender
import Machine.SailAgreement.Checks
import Machine.Theorems

/-! # What ties our fast spec to Sail (statements only)

Two facts make our own spec `RV.step` (`Machine/RV32.lean`) trustworthy without reviewing it line by line:
1. `decode_is_sail`: for every word in our encoding table, Sail's own decoder gives the same instruction.
2. `step_is_airbender`: our step does exactly what the Airbender machine (`Machine/SailAgreement/Airbender.lean`: Sail's
   `execute` plus the listed changes) does, on everything a program can see.
With 2, the final theorem holds on the Airbender machine itself: 3. `ProgramCorrect`.
Proofs (checked by `verify.sh` when the Sail model is generated): `Proof.Equiv.decode_is_sail`
(`proof/Proof/Equiv/Decode.lean`), `Proof.Equiv.step_is_airbender` (`proof/Proof/Equiv/StepIsAirbender.lean`),
`Proof.Equiv.program_correct_airbender` (`proof/Proof/Equiv/Final.lean`).

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

open Sail SailRV32 SailRV32.Functions Machine RV.ABI

namespace Airbender

variable {g : RV.RomGeometry}

/-- Our state `s` and Sail's state `σ` agree on everything a program can see: PC, registers, memory (Sail's memory is
what a LOAD sees: the ROM image below `ROM_END`, RAM above). -/
def AgreeSail (s : RV.State g) (σ : SailState) : Prop :=
  Configured g σ ∧ σ.regs .PC = s.pc ∧ (∀ i, getReg σ i = s.getReg i) ∧
  (∀ addr : RV.Word, σ.mem addr.toNat = s.loadView addr)

/-- … on the shadow RAM (RAM below `ROM_END`, which only delegations reach) and on the input. -/
def Agree (s : RV.State g) (m : Machine) : Prop :=
  AgreeSail s m.sail ∧ (∀ addr : RV.Word, addr.toNat < RV.ROM_END g → m.shadow addr = s.mem addr) ∧
    m.input = s.input

/-- 1. Sail decodes every word of our table to the same instruction (on any Airbender state). -/
def DecodeIsSail : Prop :=
  ∀ g word instr σ, RV.decode word = some instr → Configured g σ →
    runSail (ext_decode word) σ = .ok (toSail instr) σ

/-- 2. One step of our spec is one step of the Airbender machine, for either ROM geometry. -/
def StepIsAirbender : Prop :=
  ∀ (g : RV.RomGeometry) (s s' : RV.State g) m, Agree s m → RV.step s = some s' →
    ∃ m', step g m = some m' ∧ Agree s' m'

/-- `numSteps` steps of the Airbender machine with ROM geometry `g`. -/
noncomputable def run (g : RV.RomGeometry) : (numSteps : Nat) → Machine → Option Machine
  | 0,     m => some m
  | n + 1, m => (step g m).bind (run g n)

/-- What the final theorem on the Airbender machine assumes of the start: any Airbender state (`Configured`: privilege,
CSRs, memory map as after reset) at address 0, with the image `bytes` loaded and RAM zero (the shadow RAM is
arbitrary); of the input `x`, `y` (below the field moduli) and a Merkle path of fewer than 2^32 levels (its depth is
one input word), as in `RV.Assumptions` (`Machine/Theorems.lean`). -/
def Assumptions (g : RV.RomGeometry) (bytes : Array (BitVec 8)) (start : SailState) (x y0 y1 y2 y3 : RV.Word)
    (path : List Spec.MerkleStep) : Prop :=
  Configured g start ∧ path.length < 2 ^ 32 ∧ start.regs .PC = 0 ∧
  (∀ i (h : i < bytes.size), start.mem i = bytes[i]) ∧
  (∀ addr : Nat, RV.ROM_END g ≤ addr → addr < RV.RAM_END → start.mem addr = 0) ∧
  x.toNat ≤ Spec.P ∧
  y0.toNat < RV.BabyBearP ∧ y1.toNat < RV.BabyBearP ∧ y2.toNat < RV.BabyBearP ∧ y3.toNat < RV.BabyBearP

/-- 3. The final theorem on the Airbender machine itself: `RV.ProgramCorrectOf` (`Machine/Theorems.lean`), with Sail's
state in place of ours. Under the `Assumptions`, with an input starting with `x`, the 4 limbs of `y`, the 4 words of
the Fiat–Shamir claim `v` and the Merkle path (`pathInput`): if the claim and the path are right (`pathOK`: at most 32
levels, leading to the root), Airbender reaches
`halt` with `a0 = combine x`, `a1 = poly x`, `a2 … a5` the limbs of `poly4 y`, `a6, a7` the first two words of the
Blake2s (7 rounds) digest of the input, `x18 … x25` zero, and stays there; if either is wrong, Airbender never reaches
`halt`. Follows from 1 and 2 and the final theorem on our spec. -/
def ProgramCorrectOf (g : RV.RomGeometry) (bytes : Array (BitVec 8)) (halt : Nat) : Prop :=
  ∀ (start : SailState) (shadow : Shadow) (x y0 y1 y2 y3 v0 v1 v2 v3 : RV.Word) (root : Vector RV.Word 8)
    (path : List Spec.MerkleStep) (rest : List RV.Word), Assumptions g bytes start x y0 y1 y2 y3 path →
    (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path →
    ∃ (numSteps : Nat) (final' : Machine),
      run g numSteps
        ⟨start, shadow, x :: y0 :: y1 :: y2 :: y3 :: v0 :: v1 :: v2 :: v3 :: (Spec.pathInput root path ++ rest)⟩ = some final' ∧
      let final := final'.sail
      final.regs .PC = BitVec.ofNat 32 halt ∧
      getReg final a0 = Spec.combine x ∧
      (getReg final a1).toNat ≤ Spec.P ∧
      ((getReg final a1).toNat : ZMod Spec.P) = Spec.poly (x.toNat : ZMod Spec.P) ∧
      (∀ i : RV.Reg, 12 ≤ i.toNat → i.toNat ≤ 15 → (getReg final i).toNat < RV.BabyBearP) ∧
      Spec.ofLimbs (RV.bb (getReg final 12)) (RV.bb (getReg final 13)) (RV.bb (getReg final 14))
          (RV.bb (getReg final 15)) = Spec.poly4 (Spec.ofLimbs (RV.bb y0) (RV.bb y1) (RV.bb y2) (RV.bb y3)) ∧
      getReg final 16 = (Spec.blake5 #v[x, y0, y1, y2, y3])[0] ∧
      getReg final 17 = (Spec.blake5 #v[x, y0, y1, y2, y3])[1] ∧
      (∀ i : RV.Reg, 18 ≤ i.toNat → i.toNat ≤ 25 → getReg final i = 0) ∧
      ∀ moreSteps, ∃ later, run g moreSteps final' = some later ∧ later.sail.regs .PC = final.regs .PC ∧
        ∀ i, getReg later.sail i = getReg final i) ∧
    (¬ (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path) →
      ∀ (numSteps : Nat) (final' : Machine),
        run g numSteps
        ⟨start, shadow, x :: y0 :: y1 :: y2 :: y3 :: v0 :: v1 :: v2 :: v3 :: (Spec.pathInput root path ++ rest)⟩ = some final' →
        final'.sail.regs .PC ≠ BitVec.ofNat 32 halt)

/-- `ProgramCorrectOf` is not vacuous: some start and input meet its `Assumptions` with a right claim and path, and
some with a wrong one. -/
def NonVacuousOf (g : RV.RomGeometry) (bytes : Array (BitVec 8)) : Prop :=
  (∃ (start : SailState) (x y0 y1 y2 y3 v0 v1 v2 v3 : RV.Word) (root : Vector RV.Word 8)
    (path : List Spec.MerkleStep), Assumptions g bytes start x y0 y1 y2 y3 path ∧
      (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path)) ∧
  (∃ (start : SailState) (x y0 y1 y2 y3 v0 v1 v2 v3 : RV.Word) (root : Vector RV.Word 8)
    (path : List Spec.MerkleStep), Assumptions g bytes start x y0 y1 y2 y3 path ∧
      ¬ (Spec.claimOK #v[x, y0, y1, y2, y3] #v[v0, v1, v2, v3] ∧ Spec.pathOK #v[x, y0, y1, y2, y3] root path))

/-- 3. for the plain-Rust image (`demo/build/app.bin`, a regular build: 2^22-byte ROM), with the checks pinning down the
machine (`Checks.lean`), not vacuous. -/
def ProgramCorrect : Prop :=
  RV.Accepted Image.bytes ∧ MachineChecks .regular ∧ ProgramCorrectOf .regular Image.bytes Image.halt ∧
    NonVacuousOf .regular Image.bytes

/-- 3. for the field-opcode image (`demo/build/app_mop.bin`: field opcodes and the Blake2s delegation; a regular build),
with the checks, not vacuous. -/
def ProgramCorrectMop : Prop :=
  RV.Accepted ImageMop.bytes ∧ MachineChecks .regular ∧ ProgramCorrectOf .regular ImageMop.bytes ImageMop.halt ∧
    NonVacuousOf .regular ImageMop.bytes

end Airbender

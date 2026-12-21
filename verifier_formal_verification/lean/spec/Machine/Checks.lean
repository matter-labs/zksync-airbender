module
public import Machine.Theorems
public import Machine.DelegationRuns
public import ExpectedOutputs

@[expose] public section

/-! # Known answers: runs of both images and of the delegations

Concrete runs on the RV32 spec. The inputs and the expected values come from outside this Lean, from Airbender's own
Rust: `ExpectedOutputs` (`lean/generated/expected-outputs/`, printed by `tools/kat`; its header says how), where the
binaries and the delegation calls were run on Airbender's VM (`riscv_transpiler`). Proven from the final theorems
(`Theorems.lean`) and the runs of `DelegationRuns.lean`, by evaluation in the kernel (`proof/Proof/Checks/`).

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace RV.Checks
open Spec Delegation

/-! ## The images -/

/-- The input of a run: `x`, `y`, the claim `v`, then the Merkle path to `root` (`pathInput`). -/
def input (r : Expected.Run) (v : Vector Word 4) (root : Vector Word 8) (path : List MerkleStep) : List Word :=
  r.x :: r.y.toList ++ v.toList ++ pathInput root path

/-- A start at address 0 with the image `bytes` loaded, RAM zero and the input `ws` (registers arbitrary). -/
def Boots (bytes : Array (BitVec 8)) (ws : List Word) (start : State .regular) : Prop :=
  start.pc = 0 ∧ ImageLoaded bytes start ∧ RamZero start ∧ start.input = ws

/-- From every such start the program reaches `halt` with `x10 … x17 = out`. -/
def Halts (bytes : Array (BitVec 8)) (halt : Nat) (ws : List Word) (out : Vector Word 8) : Prop :=
  ∀ start, Boots bytes ws start → ∃ numSteps final, run numSteps start = some final ∧
    final.pc = BitVec.ofNat 32 halt ∧ (Vector.ofFn fun i : Fin 8 => final.getReg (BitVec.ofNat 5 (10 + i))) = out

/-- From every such start the run gets stuck: it reaches a state with no next step (the program fails). -/
def Stuck (bytes : Array (BitVec 8)) (ws : List Word) : Prop :=
  ∀ start, Boots bytes ws start → ∃ numSteps final, run numSteps start = some final ∧ step final = none

/-- Every run of `Expected.runs` on the image: it can start (a start meets `Boots`); with the right claim and the
3-level path the outputs are `out`; the claim's first word plus 1, the root's first word plus 1, or the 33-level path
(whose root is `deepRoot`, so only its depth is wrong) get it stuck. -/
def Runs (bytes : Array (BitVec 8)) (halt : Nat) : Prop :=
  ∀ r ∈ Expected.runs,
    (∃ start, Boots bytes (input r r.v r.root r.path) start) ∧
    Halts bytes halt (input r r.v r.root r.path) r.out ∧
    Stuck bytes (input r (r.v.set 0 (r.v[0] + 1)) r.root r.path) ∧
    Stuck bytes (input r r.v (r.root.set 0 (r.root[0] + 1)) r.path) ∧
    merkleRoot (blake5 #v[r.x, r.y[0], r.y[1], r.y[2], r.y[3]]) r.deepPath = r.deepRoot ∧
    Stuck bytes (input r r.v r.deepRoot r.deepPath)

/-- The runs of the plain-Rust image (`app.bin`). -/
def ImageRuns : Prop := Runs Image.bytes Image.halt

/-- The runs of the field-opcode image (`app_mop.bin`). -/
def ImageMopRuns : Prop := Runs ImageMop.bytes ImageMop.halt

/-! ## The delegations -/

/-- Where the runs below keep their words (the guests' `.bss`). -/
def base : Word := 0x1401000

/-- Memory holding the words `ws` from `base` on (zero elsewhere). -/
def wordsAtBase (ws : List Word) : Word → BitVec 8 := fun a =>
  if base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + 4 * ws.length then
    (ws.getD ((a.toNat - base.toNat) / 4) 0 >>> (8 * (a.toNat % 4))).setWidth 8 else 0

/-- The words `ws` at `base`, the registers `x10, x11, x12` (the others zero). -/
def callStart (ws : List Word) (x10 x11 x12 : Word) : State .regular :=
  { pc := 0, regFile := fun i => if i = 10 then x10 else if i = 11 then x11 else if i = 12 then x12 else 0,
    rom := fun _ => 0, mem := wordsAtBase ws }

/-- `blake2s_u32`'s layout for the one block of five words `w`: the state (the configured IV), the extended state
(only its words 12 and 14 set: the counter, 20 bytes, and the last-block flag), 8 free words, the block at `+128`. -/
def blakeLayout (w : Vector Word 5) : List Word :=
  (List.ofFn fun i : Fin 8 => configuredIV i) ++ List.replicate 12 0 ++ [20 ^^^ IV 4, 0, 0xFFFFFFFF ^^^ IV 6, 0] ++
    List.replicate 8 0 ++ w.toList ++ List.replicate 11 0

/-- Blake2s round function (CSR `0x7c7`), 7 calls from `x12 = 0x90000`. -/
def BlakeRound : Prop := ∀ c ∈ Expected.blakeRound,
  ∃ s, calls (.replicate 7 .blakeRound) (callStart (blakeLayout c.1) base (base + 128) 0x90000) = some s ∧
    readWords s.mem base 8 = c.2

/-- The round function in compression mode, 7 calls from `x12 = 0xd0000`. -/
def BlakeHash : Prop := ∀ c ∈ Expected.blakeHash,
  ∃ s, calls (.replicate 7 .blakeRound) (callStart c.1 base (base + 128) 0xd0000) = some s ∧
    readWords s.mem base 8 = c.2

/-- The `G` function (CSR `0x7c8`), 56 calls from `x12 = 0x80`; `x12` is `0x80` again. -/
def BlakeG : Prop := ∀ c ∈ Expected.blakeG,
  ∃ s, calls (.replicate 56 .blakeG) (callStart c.1 base (base + 64) 0x80) = some s ∧
    readWords s.mem base 16 = c.2 ∧ s.getReg 12 = 0x80

/-- One bigint call (CSR `0x7ca`) on `a` at `x10 = base`, `b` at `x11 = base + 32`: the number at `x10` and `x12`
after, or `none`. -/
def bigintCall (x12 : Word) (a b : Nat) : Option (Nat × Nat) :=
  (calls [.bigint] (callStart ((ofU256 a).toList ++ (ofU256 b).toList) base (base + 32) x12)).map
    fun s => (toU256 (readWords s.mem base 8), (s.getReg 12).toNat)

/-- Each bigint call of `Expected.bigint` (control `x12`, `a`, `b`) gives its answer. -/
def Bigint : Prop := ∀ c ∈ Expected.bigint, bigintCall c.1 c.2.1 c.2.2.1 = c.2.2.2

/-- Keccak-f[1600] from `x10 = 0` on the lanes at `x11 = base`: 649 special5 calls (CSR `0x7cb`), and the 361 calls
of the Keccak-f1600 circuits (CSRs `0x7cc` … `0x7ce`). -/
def Keccak : Prop := ∀ c ∈ Expected.keccak,
  (∃ s, calls (.replicate 649 .keccak) (callStart c.1 0 base 0) = some s ∧
    readLanes s.mem base 25 = c.2 ∧ s.getReg 10 = Expected.keccakX10) ∧
  (∃ s, calls f1600Calls (callStart c.1 0 base 0) = some s ∧
    readLanes s.mem base 25 = c.2 ∧ s.getReg 10 = Expected.keccakX10)

end RV.Checks

module
public import Protocol.Alg09_UpdateProgramHistory

@[expose] public section

/-! # Known answers: the BabyBear protocol, Algorithms 8 and 9

Every expected value comes from outside this Lean, by evaluation in the kernel:
- the pinned Rust (`av_gkr_compiler@8c24e61e9`), printed by `verifier_formal_verification/kat` (`cargo run`): its
  `babybear_field`, `babybear_transcript`, `babybear_pow`, `alg8` and `alg9` (Algorithm 9 by `RecursionChain`, the
  prover-side mirror of the verifier's chain, `full_statement_verifier/src/recursion_chain.rs`);
- standard Blake2s-256 (Python `hashlib.blake2s` over the words as little-endian bytes), for the block chaining with
  RFC 7693's 10 rounds;
- the appendix, for the step a rejection names.

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Protocol.BabyBear.Checks
open Spec (compressRounds)
open Fields.BabyBear (E4)

/-- The words `0, 1, …, n - 1`. -/
def upTo (n : Nat) : List Word := (List.range n).map (BitVec.ofNat 32)

/-- Montgomery words (`base.rs:445`, `:412`). -/
def Montgomery : Prop :=
  ofMont 1 = 943718400 ∧ ofMont 0x78000001 = 0 ∧ ofMont 0xffffffff = 1069547522 ∧ toMont 1 = 0x0ffffffe

/-- A run's result: the step it rejects at, or what it returns. -/
def outcome {α : Type} : Except String α → String ⊕ α
  | .error step => .inl step
  | .ok x => .inr x

def a : E4 := ⟨1, 2, 3, 4⟩
def b : E4 := ⟨5, 2013265920, 7, 123456789⟩

def E4Arithmetic : Prop :=
  a * b = ⟨47542486, 1405566904, 702783415, 123456820⟩ ∧ a + b = ⟨6, 1, 10, 123456793⟩ ∧
    a - b = ⟨2013265917, 3, 2013265917, 1889809136⟩

/-- The block chaining is Blake2s: with 10 rounds, Blake2s-256 of 0, 64 and 68 bytes. -/
def Blake2s10 : Prop :=
  blake2s (compressRounds 10) [] =
    #v[0x307a2169, 0x94809079, 0xd02111e1, 0x7c4a3542, 0x48b6551f, 0x1ea5a12c, 0xfd0d251b, 0xf9eed01e] ∧
  blake2s (compressRounds 10) (upTo 16) =
    #v[0xc6449764, 0xa856e2f9, 0x1dd57ef7, 0x1f310eb0, 0xbd83507a, 0xa9b498d6, 0x387809a5, 0x264a7830] ∧
  blake2s (compressRounds 10) (upTo 17) =
    #v[0x5dc251e2, 0x70cc4dcc, 0x4eb2df01, 0x64bc61e2, 0xc62fe67d, 0xd7e61a2c, 0x67dfecc7, 0xc5e8c904]

-- the transcript (below, `babyBear laws` is the path, given any proof `laws` of `E4`'s field laws)
def sa : Digest :=
  #v[0x9e99fb4c, 0xc710be05, 0x0d5ece94, 0x6f478d6d, 0x60e16d71, 0x5a4f7896, 0x1e2a1a07, 0x5577f193]

def InitAbsorb : Prop := ∀ laws : E4.FieldLaws,
  (babyBear laws).transcript.init (upTo 20) = sa ∧
  (babyBear laws).transcript.absorbWords sa [0xdeadbeef, 1, 2] =
    #v[0x8a41bc57, 0xfde3ef20, 0x71bf7f38, 0x0b57bd6b, 0xa79c5e8e, 0x2059ede9, 0x7172f6c5, 0x0421f2a4] ∧
  (babyBear laws).transcript.absorbWords sa [] =
    #v[0xaadc19d1, 0x2353af12, 0xd182b4ca, 0x72ac33ac, 0x1a36c8d8, 0x22575b8c, 0x5705eee2, 0x9a2b1d0e] ∧
  (babyBear laws).transcript.absorbElements sa [a, b] =
    #v[0xad7624e4, 0xb32f45bd, 0x1e282022, 0xb189b697, 0x192e14b4, 0x53948bde, 0xe9cfe069, 0x45e687fa]

def sDraw : Digest :=
  #v[0xe32767eb, 0x25e8b60f, 0x910e6ff2, 0xe4610bfa, 0xcda8681e, 0xca5b8fd9, 0x3e46c457, 0x39da5c85]

def Draw : Prop := ∀ laws : E4.FieldLaws,
  (babyBear laws).transcript.drawElements 3 sa = (#v[⟨10998325, 1139812079, 649826091, 1326871990⟩,
    ⟨1188451508, 1932181371, 329008077, 1152370372⟩, ⟨541427531, 1778051754, 1753299848, 594707044⟩], sDraw) ∧
  -- a draw of at most 8 words leaves the seed: two draws with nothing absorbed between them return the same
  -- challenges
  (let (x, s) := (babyBear laws).transcript.drawElements 2 sa; (babyBear laws).transcript.drawElements 2 s = (x, sa) ∧
    x = #v[⟨10998325, 1139812079, 649826091, 1326871990⟩, ⟨1188451508, 1932181371, 329008077, 1152370372⟩])

/-- Skipping the first word, as after a proof of work: the words cross into the second digest, which is the seed
left. -/
def DrawSkip : Prop :=
  drawSkip Spec.compress 1 2 sa = (#v[⟨1139812079, 649826091, 1326871990, 1188451508⟩,
    ⟨1932181371, 329008077, 1152370372, 541427531⟩], sDraw)

def ProofOfWork : Prop := ∀ laws : E4.FieldLaws,
  (babyBear laws).transcript.powDrawElements 0 0 1 sa = some (#v[⟨1515250498, 895784673, 169077111, 372696986⟩],
    #v[0x0ffc46bf, 0x87537087, 0xae1857bc, 0x4a803014, 0x089befc9, 0x81c8053d, 0x7f999826, 0xcca90b0d]) ∧
  (babyBear laws).transcript.powDrawElements 8 1064 1 sa = some (#v[⟨914607302, 700801565, 64497820, 1546678099⟩],
    #v[0x0096bed4, 0x9bb3a07e, 0xe6e372f8, 0x1fcc762b, 0x6b5467da, 0x68307841, 0x7ea2a959, 0xdd7afa99]) ∧
  (babyBear laws).transcript.powDrawElements 8 0 1 sa = none ∧
  -- Algorithm 1a, step 4: the memory PoW, then `r_mem` and `η`
  -- (`GKRExternalChallenges::draw_from_blake_transcript_seed`, `prover/src/definitions/mod.rs:291-341`)
  ((babyBear laws).transcript.powDrawElements 8 1064 7 sa).map (·.1) = some
    #v[⟨914607302, 700801565, 64497820, 1546678099⟩, ⟨124340130, 451133599, 1718508170, 282525278⟩,
      ⟨549996603, 440833538, 1145538706, 1359530302⟩, ⟨244446452, 203431860, 1965555729, 844840704⟩,
      ⟨1915589273, 1604980228, 1573596731, 854446143⟩, ⟨1523660644, 678945148, 499022110, 1499593457⟩,
      ⟨1621582533, 489243281, 1510946942, 332564949⟩]

-- Algorithm 8: register `j > 0` holds `0x10001·j + 0xabcd0000·(j mod 2)` (mod 2^32), last written at
-- `(1000 + j, j mod 3)` (x31 at `(2^32 - 1, 1)`: reduced mod p); the PC `0x1234abcd` at `(77, 1)`
def fin : Final where
  regs := Vector.ofFn fun j => if j.val = 0 then ⟨0, 0, 0⟩ else
    ⟨BitVec.ofNat 32 (0x10001 * j.val + 0xabcd0000 * (j.val % 2)),
      if j.val = 31 then 0xffffffff else BitVec.ofNat 32 (1000 + j.val), BitVec.ofNat 32 (j.val % 3)⟩
  pc := ⟨0x1234abcd, 77, 1⟩

def rMem : RMem E4 where
  r := Vector.ofFn fun i => ⟨i.val + 1, 10 * i.val, 7, 2013265920 - i.val⟩
  eta := ⟨5, 6, 7, 8⟩

def readBoundary : E4 := ⟨784207312, 1982490122, 1401689085, 1565500270⟩
def writeBoundary : E4 := ⟨11344303, 572132873, 636029055, 232059815⟩

def CloseMemory : Prop := ∀ laws : E4.FieldLaws,
  (fin.events.map (L (path := babyBear laws) rMem)).prod = readBoundary ∧
  (initialEvents.map (L (path := babyBear laws) rMem)).prod = writeBoundary ∧
  outcome ((closeMemory (path := babyBear laws) fin rMem writeBoundary readBoundary).run' ⟨[], sa⟩) = .inr () ∧
  outcome ((closeMemory (path := babyBear laws) fin rMem 1 1).run' ⟨[], sa⟩) = .inl "8.3"

-- Algorithm 9: caps `[[c₀, c₁], [c₂]]`, final PC `0x12340`
def caps : List Cap :=
  [[#v[1, 2, 3, 4, 5, 6, 7, 8], #v[9, 10, 11, 12, 13, 14, 15, 16]], [.replicate 8 0xffffffff]]

/-- A final state with PC `0x12340` and `h` in `x₁₈ … x₂₅`. -/
def finH (h : Digest) : Final where
  regs := Vector.ofFn fun j => ⟨if 18 ≤ j.val then h.toList.getD (j.val - 18) 0 else 0, 0, 0⟩
  pc := ⟨0x12340, 0, 0⟩

def endParams : Digest :=
  #v[0x200f907f, 0x1d1af9c7, 0x775a3fe8, 0x4c194b3c, 0x6801d4c4, 0xdb8c0659, 0xcc336f06, 0xfafab6e3]
def EndParamsHash : Prop :=
  blake2s Spec.compress (0x12340 :: List.replicate 15 0 ++ caps.flatMap Cap.words) = endParams

def hPrev : Digest :=
  #v[0x3f4ca6a2, 0xd42ed7af, 0x0ea9c2a0, 0x06b1daed, 0x565ae666, 0x7e88488b, 0x07fad5db, 0xe225ffb4]
def hPrev2 : Digest :=
  #v[0x759b6cd0, 0x28590d70, 0x827c0b5d, 0xd812b06a, 0xbe59d36c, 0x74b350ee, 0x7acaf36a, 0x1ca742b2]

/-- Algorithm 9 on `fin`, with `proof` left to read. -/
def history (laws : E4.FieldLaws) (mode : HistoryMode) (fin : Final) (proof : List Word) : String ⊕ Digest :=
  outcome ((updateProgramHistory (laws := laws) (c := Spec.compress) mode fin caps).run' ⟨proof, sa⟩)

def UpdateProgramHistory : Prop := ∀ laws : E4.FieldLaws,
  history laws .base (finH (.replicate 8 0)) [] =
    .inr #v[0x5250b5f0, 0xe8e80b3d, 0xce07d9b2, 0xf1f4c66d, 0xc028038f, 0x331805dc, 0x4557ea21, 0xf8d2ef6c] ∧
  history laws .base (finH hPrev) [] = .inl "9.2.base.1" ∧
  -- the previous program differs (preimage `100, …, 115`), or is this one (preimage `200, …, 207 ‖ endParams`)
  history laws .continuation (finH hPrev) ((List.range 16).map (BitVec.ofNat 32 <| 100 + ·)) =
    .inr #v[0x8e7d74e5, 0x39a43c45, 0xfb1164da, 0x69e25106, 0xc0479ee6, 0xe0c7ce76, 0x3761262e, 0x02c8f943] ∧
  history laws .continuation (finH hPrev2) ((List.range 8).map (BitVec.ofNat 32 <| 200 + ·) ++ endParams.toList) =
    .inr hPrev2 ∧
  history laws .continuation (finH hPrev2) ((List.range 16).map (BitVec.ofNat 32 <| 100 + ·)) =
    .inl "9.2.continuation.2" ∧
  history laws .continuation (finH hPrev) (upTo 15) = .inl "malformed proof"

end Protocol.BabyBear.Checks

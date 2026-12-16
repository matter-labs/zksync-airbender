module
public import Protocol.Core
public import Machine.SpecBlake
public import Fields.BabyBear

@[expose] public section

/-! # The BabyBear protocol: BabyBear's quartic extension, the proof as RISC-V input words, a Blake2s transcript

Appendix, "Fiat–Shamir challenges", "BabyBear:" bullets. The field `E4` is `Fields.BabyBear.E4`
(`spec/Fields/BabyBear/Defs.lean`). Code: `field/src/baby_bear/`, `transcript/src/blake2s.rs`,
`non_determinism_source/src/lib.rs` (all `path:line` at `av_gkr_compiler@8c24e61e9`). -/

namespace Protocol.BabyBear
open Spec (configuredIV)
export Fields.BabyBear (p F E4)
open Fields.BabyBear (E4)    -- for `E4.FieldLaws`, `E4.field` (an `export` alone does not resolve them)

/-- Montgomery form (`base.rs:18-31`): a word `w` of the proof or of the transcript stands for `(w mod p)·R⁻¹`
(`base.rs:445-455`, `non_determinism_source/src/lib.rs:39-43`); a field element `x` is absorbed as the word
`x·R mod p` (`as_u32_raw_repr_reduced`, `base.rs:412-414`). -/
def R : F := 2 ^ 32
def ofMont (w : Word) : F := (w.toNat : F) * R⁻¹
def toMont (x : F) : Word := BitVec.ofNat 32 (x * R).val

/-- An element as four words in coefficient order, read as Montgomery; and as absorbed, also within a run of words
(the chunk transcript's `r_mem`, `flatten_into_fixed_size_buffer`, `prover/src/definitions/mod.rs:260-289`). -/
def E4.ofWords (w : Nat → Word) : E4 := ⟨ofMont (w 0), ofMont (w 1), ofMont (w 2), ofMont (w 3)⟩
def E4.words (x : E4) : List Word := [x.c0, x.c1, x.c2, x.c3].map toMont

/-- A Blake2s compression (chaining value, block, byte counter, last block); the verifier's is `Spec.compress`
(7 rounds). A parameter, so that the hash can be modelled as a random oracle. -/
abbrev Compress := Vector Word 8 → Vector Word 16 → Word → Bool → Vector Word 8

/-- Blake2s from the chaining value `h` over the words `m` (as little-endian bytes): 16-word blocks, the last one
zero-padded and final, the counter the bytes hashed so far; no words: one zero block, counter 0 (`blake2s.rs:58-79`,
`:193-236`; `blake2s_u32/src/state_with_extended_control/baseline_impl.rs:116-160`). -/
def hashFrom (c : Compress) (h : Digest) (m : List Word) : Digest :=
  let blocks := max 1 ((m.length + 15) / 16)
  (List.range blocks).foldl (init := h) fun h i =>
    let block := Vector.ofFn fun j => m.getD (16 * i + j) 0
    let bytes := min (4 * m.length) (64 * (i + 1))
    c h block (.ofNat 32 bytes) (i + 1 == blocks)

/-- Blake2s (unkeyed, 32-byte digest) of the words `m`: a new transcript (`blake2s.rs:26-35`), the program-history
hash BLAKE2s† (`full_statement_verifier/src/recursion_chain.rs:3-15`). -/
def blake2s (c : Compress) (m : List Word) : Digest := hashFrom c (Vector.ofFn configuredIV) m

/-- The `k` digests a draw from the seed `s` reads: `s`, `blake2s s`, `blake2s (blake2s s)`, …; the last one is the
seed it leaves (`blake2s.rs:259-292`, `:305-334`). So a draw starts at the seed's word 0, and two draws with nothing
absorbed between them read the same words. -/
def digests (c : Compress) (s : Digest) : Nat → List Digest
  | 0 => []
  | k + 1 => s :: digests c (blake2s c s.toList) k

/-- `n` challenges in one draw, four words each, after skipping `skip` words (`blake2s.rs:737-759`;
`verifier_generator/src/utils/transcript.rs:47-71`, `:128-153`). -/
def drawSkip (c : Compress) (skip n : Nat) (s : Digest) : Vector E4 n × Digest :=
  let ds := digests c s ((skip + 4 * n + 7) / 8)
  let ws := (ds.flatMap Vector.toList).drop skip
  (Vector.ofFn fun i => E4.ofWords fun j => ws.getD (4 * i + j) 0, ds.getLastD s)

/-- The proof of work (`blake2s.rs:338-391`): `blake2s (s ‖ lo ‖ hi)` of the seed and the nonce, low word first, is
the new seed; accepted if its word 0 has `bits` leading zeros (`bits ≤ 32`); the challenges skip that word
(`transcript.rs:128-153`). Callers that skip a 0-bit PoW altogether (`prover/src/definitions/mod.rs:298-313`)
decide that themselves. -/
def powDrawElements (c : Compress) (bits : Nat) (nonce : Nonce) (n : Nat) (s : Digest) :
    Option (Vector E4 n × Digest) :=
  let h := blake2s c (s.toList ++ [nonce.extractLsb' 0 32, nonce.extractLsb' 32 32])
  if bits ≤ 32 ∧ h[0].toNat < 2 ^ (32 - bits) then some (drawSkip c 1 n h) else none

/-- The Blake2s transcript: the seed is a digest. -/
abbrev transcript (c : Compress) : Transcript E4 where
  Seed := Digest
  init := blake2s c
  -- code: the seed is the chaining value of the next hash, counter from 0 (`blake2s.rs:58-79`); the appendix does
  -- not say how absorbs chain
  absorbWords := hashFrom c
  absorbElements s xs := hashFrom c s (xs.flatMap E4.words)
  -- code: a drawn coefficient is `(w mod p)·R⁻¹`, not `w mod p` (`base.rs:445-455`); a draw restarts at the seed
  drawElements := drawSkip c 0
  powDrawElements := powDrawElements c

/-- The BabyBear path with Blake2s compression `c` (the verifier's is `Spec.compress`); its field is `E4`, given the
field laws `laws` (`spec/Fields/BabyBear.lean`). -/
abbrev babyBear (laws : E4.FieldLaws) (c : Compress := Spec.compress) : ProvingPath where
  E := E4
  field := E4.field laws
  -- the RISC-V verifier's input, one word per read (`non_determinism_source/src/lib.rs:28-33`)
  Proof := List Word
  transcript := transcript c

variable {laws : E4.FieldLaws} {c : Compress}    -- the path's field laws and compression, as `babyBear`'s

/-- "Prover sends" a 32-bit word: the next input word. -/
def sendWord : Verifier (babyBear laws c) Word := fun s =>
  match s.proof with
  | w :: rest => .ok (w, { s with proof := rest })
  | [] => .error "malformed proof"

/-- "Prover sends" `n` words. -/
def sendWords (n : Nat) : Verifier (babyBear laws c) (Vector Word n) := repeatN sendWord n

end Protocol.BabyBear

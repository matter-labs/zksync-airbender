module
public import Protocol.Core
public import Machine.Keccak
public import Fields.Proth120

@[expose] public section

/-! # The Proth120 protocol: the prime field `q = 7·2^120 + 1`, the proof as calldata, a Keccak256 transcript

Appendix, "Fiat–Shamir challenges", "Proth120:" bullets; `E` is the prime field itself, `Fields.Proth120.F`
(`spec/Fields/Proth120/Defs.lean`). Code: the L1 verifier
`verifier_evm/src/templates/*.sol`, which `transcript/src/keccak256.rs` mirrors byte for byte (all `path:line` at
`av_gkr_compiler@8c24e61e9`). -/

namespace Protocol.Proth120
open Spec (Lane)
export Fields.Proth120 (q F)
open Fields.Proth120 (QPrime)    -- the claim that `q` is prime (`spec/Fields/Proth120.lean`)

abbrev Byte := BitVec 8
/-- A Keccak256 digest; the transcript seed. -/
abbrev Bytes32 := Vector Byte 32

/-- The number with big-endian bytes `bs`. -/
def beNat (bs : List Byte) : Nat := bs.foldl (fun n b => 256 * n + b.toNat) 0
/-- `n mod 256^k` as `k` big-endian bytes. -/
def beBytes (k n : Nat) : List Byte := (List.range k).reverse.map fun i => BitVec.ofNat 8 (n / 256 ^ i)
/-- A word's four bytes, little-endian. -/
def leBytes (w : Word) : List Byte := [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- The Keccak-f[1600] permutation; the verifier's is `Spec.keccakF`. A parameter, so that the hash can be modelled
as a random oracle. -/
abbrev Permute := Vector Lane 25 → Vector Lane 25

/-- Lane `j` of the block at byte `off` of `m`: its bytes `8j … 8j + 7`, little-endian. -/
def lane (m : List Byte) (off j : Nat) : Lane :=
  (List.range 8).foldl (fun x k => x ||| (m.getD (off + 8 * j + k) 0).setWidth 64 <<< (8 * k)) 0

/-- Keccak256 (Ethereum's `keccak256`: the Keccak sponge with a 136-byte rate, padding `0x01 0x00 … 0x80`, a 32-byte
digest). -/
def keccak256 (f : Permute) (m : List Byte) : Bytes32 :=
  let k := 136 - m.length % 136
  let m := m ++ List.ofFn (n := k) fun i => (if i.val = 0 then 1 else 0) ||| (if i.val = k - 1 then 0x80 else 0)
  let A := (List.range (m.length / 136)).foldl (fun A b =>
    f (Vector.ofFn fun j => if j.val < 17 then A[j] ^^^ lane m (136 * b) j else A[j])) (Vector.replicate 25 0)
  Vector.ofFn fun i => (A[i.val / 8]'(by omega) >>> (8 * (i.val % 8))).setWidth 8

/-- The seeds `S₁ … S_k` of `k` challenges from `S₀ = s`: `Sᵢ = Keccak256(Sᵢ₋₁)`. -/
def seeds (f : Permute) (s : Bytes32) : Nat → List Bytes32
  | 0 => []
  | k + 1 => let s := keccak256 f s.toList; s :: seeds f s k

/-- `n` challenges: challenge `i` is the first 16 bytes of `Sᵢ`, big-endian, mod q; the seed left is `Sₙ`
(`keccak256.rs:64-71`, `whir.sol:109-115`). -/
def drawElements (f : Permute) (n : Nat) (s : Bytes32) : Vector F n × Bytes32 :=
  let ss := seeds f s n
  (Vector.ofFn fun i => (beNat ((ss.getD i s).toList.take 16) : F), ss.getLastD s)

/-- The proof of work: `Keccak256(S ‖ nonce)`, the nonce as eight big-endian bytes, is the new seed; accepted if it
has `bits` leading zeros (`keccak256.rs:74-105`, `:168-174`; `whir.sol:153-162`); the challenges follow as a plain
draw, which hashes the PoW digest first (as `draw_random_field_elements_with_pow`, `keccak256.rs:248-259`). Callers
that skip a 0-bit PoW altogether decide that themselves. -/
def powDrawElements (f : Permute) (bits : Nat) (nonce : Nonce) (n : Nat) (s : Bytes32) :
    Option (Vector F n × Bytes32) :=
  let h := keccak256 f (s.toList ++ beBytes 8 nonce.toNat)
  if bits ≤ 256 ∧ beNat h.toList < 2 ^ (256 - bits) then some (drawElements f n h) else none

/-- The Keccak256 transcript: the seed is a digest. -/
abbrev transcript (f : Permute) : Transcript F where
  Seed := Bytes32
  -- `Keccak256(m)` (`keccak256.rs:111-121`)
  init m := keccak256 f (m.flatMap leBytes)
  -- `S ← Keccak256(S ‖ m)`, words little-endian, field elements as 16 big-endian bytes (`keccak256.rs:43-60`)
  absorbWords s m := keccak256 f (s.toList ++ m.flatMap leBytes)
  absorbElements s xs := keccak256 f (s.toList ++ xs.flatMap fun x => beBytes 16 x.val)
  drawElements := drawElements f
  powDrawElements := powDrawElements f

/-- The Proth120 path with Keccak-f[1600] permutation `f` (the verifier's is `Spec.keccakF`); its field is `F`, given
that `q` is prime, `qPrime` (`spec/Fields/Proth120.lean`). -/
abbrev proth120 (qPrime : QPrime) (f : Permute := Spec.keccakF) : ProvingPath where
  E := F
  field := Fields.Proth120.field qPrime
  -- the L1 verifier's calldata (`verifier_evm/src/encoding/mod.rs:1-18`), read by the verbs below
  Proof := List Byte
  transcript := transcript f

variable {qPrime : QPrime} {f : Permute}    -- the path's primality of `q` and permutation, as `proth120`'s

/-- "Prover sends" a byte of calldata. -/
def sendByte : Verifier (proth120 qPrime f) Byte := fun s =>
  match s.proof with
  | b :: rest => .ok (b, { s with proof := rest })
  | [] => .error "malformed proof"

/-- "Prover sends" a 32-bit word: four bytes, little-endian (`encoding/mod.rs:6`). -/
def sendWord : Verifier (proth120 qPrime f) Word := do
  let b ← repeatN sendByte 4
  pure (b[3] ++ b[2] ++ b[1] ++ b[0])

/-- "Prover sends" a PoW nonce: eight bytes, big-endian (`encoding/mod.rs:7`). -/
def sendNonce : Verifier (proth120 qPrime f) Nonce := do
  pure (.ofNat 64 (beNat (← repeatN sendByte 8).toList))

/-- "Prover sends" a Merkle digest truncated to 25 bytes; read with seven zero bytes appended, as eight big-endian
words (`encoding/digest.rs:5-15`, `templates/whir.sol:150-152`). -/
def sendDigest : Verifier (proth120 qPrime f) Digest := do
  let bs := (← repeatN sendByte 25).toList ++ List.replicate 7 0
  pure (Vector.ofFn fun i => .ofNat 32 (beNat ((bs.drop (4 * i)).take 4)))

/-- "Prover sends" `k` numbers of `width` bits each, packed most significant bit first and zero-padded to whole bytes
(`encoding/runs.rs:21-53`); nonzero padding rejects at `step`. -/
def sendRun (width k : Nat) (step : String) : Verifier (proth120 qPrime f) (Vector Nat k) := do
  let bytes ← repeatN sendByte ((width * k + 7) / 8)
  let run := beNat bytes.toList
  let pad := 8 * ((width * k + 7) / 8) - width * k
  require (run % 2 ^ pad = 0) step
  pure (Vector.ofFn fun i => run / 2 ^ (pad + width * (k - 1 - i)) % 2 ^ width)

end Protocol.Proth120

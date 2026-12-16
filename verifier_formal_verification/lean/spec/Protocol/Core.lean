module
public import Mathlib.Algebra.Field.Defs

@[expose] public section

/-! # The Verifier's language

The appendix states each algorithm once for both protocols; what differs between them (the field, how the proof
is encoded, the Fiat–Shamir hash) is a `ProvingPath` (appendix, "Fiat–Shamir challenges"). An algorithm is a
`Verifier path`: it reads what the Prover sends, keeps the transcript, and returns or rejects at an appendix step. -/

namespace Protocol

abbrev Word := BitVec 32
abbrev Digest := Vector Word 8
abbrev Nonce := BitVec 64

/-- A Merkle-tree cap: its digests. -/
abbrev Cap := List Digest

/-- A cap's words, digest after digest. -/
def Cap.words (cap : Cap) : List Word := cap.flatMap Vector.toList

/-- A Fiat–Shamir transcript over the field `E` (appendix, "Fiat–Shamir challenges"). -/
structure Transcript (E : Type) where
  /-- The transcript seed. -/
  Seed : Type
  /-- A new transcript that absorbed the words `m`. -/
  init : (m : List Word) → Seed
  /-- "Both parties absorb" words. -/
  absorbWords : Seed → List Word → Seed
  /-- "Both parties absorb" field elements. -/
  absorbElements : Seed → List E → Seed
  /-- "Both parties draw" `n` challenges, in one draw. The code never draws none (`transcript/src/blake2s.rs:264`);
  here `n = 0` draws nothing and leaves the seed. -/
  drawElements : (n : Nat) → Seed → Vector E n × Seed
  /-- "Prover sends the nonce" of a proof of work for `bits`, both parties absorb it and draw `n` challenges from the
  words after the PoW word; `none`: rejected (fewer than `bits` leading zeros). -/
  powDrawElements : (bits : Nat) → Nonce → (n : Nat) → Seed → Option (Vector E n × Seed)

/-- A proving path: its field, how its proof is encoded, and its transcript. -/
structure ProvingPath where
  /-- The field of challenges and claims, with decidable equality. -/
  E : Type
  [field : Field E]
  [decEq : DecidableEq E]
  /-- What the Prover has sent and the Verifier has not read yet. -/
  Proof : Type
  transcript : Transcript E

attribute [instance] ProvingPath.field ProvingPath.decEq

/-- What the Prover has yet to send, and the running transcript. -/
structure Session (path : ProvingPath) where
  proof : path.Proof
  seed : path.transcript.Seed

/-- A run of the Verifier: reads the proof, keeps the transcript, or rejects with the appendix step it fails at
("malformed proof": the proof ends early or does not decode). -/
abbrev Verifier (path : ProvingPath) := StateT (Session path) (Except String)

variable {path : ProvingPath}    -- the proving path the algorithms below run on
local notation "E" => path.E     -- its field, written `E` as in the appendix

/-- "Verifier requires `ok`" (appendix step `step`). -/
def require (ok : Bool) (step : String) : Verifier path Unit := unless ok do throw step

/-- `n` reads by `read`, in order (by recursion, not `Vector.ofFnM`, which the kernel does not evaluate). -/
def repeatN {α : Type} (read : Verifier path α) : (n : Nat) → Verifier path (Vector α n)
  | 0 => pure #v[]
  | n + 1 => do let xs ← repeatN read n; let x ← read; pure (xs.push x)

/-- "Both parties initialize the transcript" by absorbing the words `m`. -/
def initTranscript (m : List Word) : Verifier path Unit := modify fun s => { s with seed := path.transcript.init m }

/-- "Both parties draw" `n` challenges. -/
def drawElements (n : Nat) : Verifier path (Vector E n) := modifyGet fun s =>
  let (xs, seed) := path.transcript.drawElements n s.seed
  (xs, { s with seed })

/-- "Both parties absorb" the Prover's `nonce`, check its proof of work for `bits` (else reject at `step`) and draw
`n` challenges. -/
def powDrawElements (bits : Nat) (nonce : Nonce) (n : Nat) (step : String) : Verifier path (Vector E n) := do
  let s ← get
  let some (xs, seed) := path.transcript.powDrawElements bits nonce n s.seed | throw step
  set { s with seed }
  pure xs

end Protocol

module
public import Protocol.Proth120
public import Protocol.Alg08_CloseMemory

@[expose] public section

/-! # Algorithm 1b, TerminalStatement: the Proth120 protocol's entry point, the L1 verifier

Code: `verifier_evm/src/templates/gkr.sol`, `whir.sol` and the calldata decoder they are generated with,
`verifier_evm/src/generator/calldata_decoder.rs` (all `path:line` at `av_gkr_compiler@8c24e61e9`). -/

namespace Protocol
open Proth120 (F Permute proth120 sendWord sendNonce sendDigest sendRun)
open Fields.Proth120 (QPrime)

/-- Algorithm 3b, SeededChunk, supplied until `Protocol/Alg03_Chunk.lean` exists: given `r_mem`, `r_lookup`, `b` and the
cap groups `(MemoryCaps, WitnessCaps, SetupCaps)`, it reads its part of the proof, continues the transcript and
returns `(RS_chunk, WS_chunk)` and `(RS_IT, WS_IT)`. -/
abbrev SeededChunk (path : ProvingPath) :=
  RMem path.E → Vector path.E 2 → Vector Word 2 → Cap × Cap × Cap →
    Verifier path ((path.E × path.E) × (path.E × path.E))

variable {qPrime : QPrime} {f : Permute}    -- `q` is prime (`spec/Fields/Proth120.lean`), as `proth120` takes it

/-- Algorithm 1b, step 1: the registers as words, the 33 timestamps as 19-bit limb pairs (low, high) and the eight
digests of `MemoryCaps`; `fin` takes the hardcoded exit PC (`calldata_decoder.rs:323-328`, `:338-367`). -/
def receiveFinal (exitPc : Word) : Verifier (proth120 qPrime f) (Final × Cap) := do
  let x ← repeatN sendWord 32
  let ts ← sendRun 19 66 "1b.1"
  let memoryCaps ← repeatN sendDigest 8
  let t (i : Nat) : Word := .ofNat 32 (ts.toList.getD i 0)
  let fin : Final := ⟨Vector.ofFn fun j => ⟨x[j], t (2 * j), t (2 * j + 1)⟩, ⟨exitPc, t 64, t 65⟩⟩
  return (fin, memoryCaps.toList)

/-- Algorithm 1b, TerminalStatement, with the Verifier's hardcoded `SetupCaps`, `SetupFrontierCaps`, exit PC and
memory/lookup-PoW threshold (`gkr.sol:242-288`, `:367-425`, `:764-789`; `whir.sol:600-603`). -/
def terminalStatement (setupCaps setupFrontierCaps : Cap) (exitPc : Word) (powBits : Nat)
    (seededChunk : SeededChunk (proth120 qPrime f)) (expectedHistoryDigest : Digest) :
    Verifier (proth120 qPrime f) (Vector Word 8) := do
  let (fin, memoryCaps) ← receiveFinal exitPc                                                           -- 1b.1
  let b : Vector Word 2 := #v[0, 1]                                                                     -- 1b.2
  initTranscript (fin.words ++ b.toList ++ setupCaps.words ++ memoryCaps.words)                         -- 1b.2
  let rMem ← powDrawElements powBits (← sendNonce) 7 "1b.3"                                             -- 1b.3
  let rLookup ← drawElements 2                                                                          -- 1b.3
  let r : RMem F := ⟨rMem.take 6, rMem[6]⟩
  let ((RSchunk, WSchunk), (RSit, WSit)) ← seededChunk r rLookup b (memoryCaps, [], setupFrontierCaps)  -- 1b.4
  -- code: the calldata must be read to its end (`whir.sol:600-603`)
  require (← get).proof.isEmpty "malformed proof"
  -- code: the contract checks this before WHIR (`gkr.sol:764`, `:780`); only the step a rejection names differs
  closeMemory fin r (RSchunk * RSit) (WSchunk * WSit)                                                   -- 1b.5
  -- code: the contract reports `h_prev` to its registry, which compares it (`gkr.sol:21-27`, `:770-771`, `:784-789`)
  require (fin.hPrev = expectedHistoryDigest) "1b.6"
  return fin.output                                                                                     -- 1b.7

end Protocol

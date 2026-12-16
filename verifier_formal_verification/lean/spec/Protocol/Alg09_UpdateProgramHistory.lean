module
public import Protocol.BabyBear
public import Protocol.Alg08_CloseMemory

@[expose] public section

/-! # Algorithm 9, UpdateProgramHistory: the digest of the chain of verified programs

Only Algorithm 1a runs it, so only on the BabyBear protocol; BLAKE2s† is `blake2s c`. -/

namespace Protocol
open BabyBear (Compress blake2s babyBear sendWords)
open Fields.BabyBear (E4)

variable {laws : E4.FieldLaws}    -- the field laws of `E4` (`spec/Fields/BabyBear.lean`), as `babyBear` takes them

/-- Algorithm 1a's history mode: start a program-history chain, or continue one. -/
inductive HistoryMode | base | continuation


/-- Algorithm 9, UpdateProgramHistory (code: `full_statement_verifier/src/unrolled_proof_statement.rs:277-360`,
`unified_circuit_statement.rs:214-295`). BLAKE2s† is Blake2s with 7 rounds from the configured IV
(`recursion_chain.rs:3-15`). -/
def updateProgramHistory {c : Compress} (mode : HistoryMode) (fin : Final) (setupCaps : List Cap) :
    Verifier (babyBear laws c) Digest := do
  let H (a b : Digest) := blake2s c (a.toList ++ b.toList)                                      -- BLAKE2s†(a ‖ b)
  let hPrev := fin.hPrev                                                                        -- 9.1
  let endParams := blake2s c (fin.pc.value :: List.replicate 15 0 ++ setupCaps.flatMap Cap.words) -- 9.1
  match mode with
  | .base =>
    require (hPrev = .replicate 8 0) "9.2.base.1"
    return H (.replicate 8 0) endParams                                                         -- 9.2.base.2
  | .continuation =>
    let hPrevPrev ← sendWords 8; let endParamsPrev ← sendWords 8                                -- 9.2.continuation.1
    require (hPrev = H hPrevPrev endParamsPrev) "9.2.continuation.2"
    return if endParamsPrev = endParams then hPrev else H hPrev endParams                       -- 9.2.continuation.3

end Protocol

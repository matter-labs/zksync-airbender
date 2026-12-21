module
public import Protocol.Alg01b_TerminalStatement

@[expose] public section

/-! # Known answers: Algorithm 1b, steps 1 and 2, on the recorded L1 wrap proof

Input: the first 493 bytes (registers, timestamps, `MemoryCaps`, PoW nonce) of the recorded calldata
`verifier_evm/debug_data/l1_wrap/single_tx_calldata.hex`. Expected values from outside this Lean
(`av_gkr_compiler@8c24e61e9`):
- the transcript preimage from the proof bundle it encodes (`fixtures/chains/pessimistic_conjecture/l1.json.zlib`),
  by `verifier_evm::commit_seed_preimage`, printed by `verifier_formal_verification/kat` (`terminal`), which also
  checks the PoW at that bundle's 20 bits on its seed with the recorded nonce;
- `y` and `h_prev` from the recorded registry mark `verifier_evm/debug_data/l1_wrap/verified_mark.hex`;
- `SetupCaps` and the exit PC `0x0003fddc` from the generated contract
  `verifier_evm/generated_contracts/l1_wrap/merged/src/GkrWhirVerifier.sol` (its code-tail cap, and `0xdcfd0300`
  byte-swapped).
The seed itself is not checked here: hashing the 916-byte preimage takes seven Keccak-f[1600], about 50 s in the
kernel; `Checks/Proth120.lean` checks `init` on two blocks. The whole algorithm runs below with a stand-in
permutation (`id`), no PoW and Algorithm 3b stubbed, for the steps it rejects at (from the appendix) and its output
`y` (from the recorded mark).

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Protocol.Proth120.Checks
open Fields.Proth120 (QPrime)    -- `proth120 qPrime`: the path, given any proof `qPrime` that `q` is prime

/-- 17 lines of 29 bytes. -/
def calldata : List Byte := List.flatMap (beBytes 29) [
    0x00000000e0fa030060fd8700002888000000000006188ddb8802ee679f,
    0x4afd0590fd870000000000900000000000000000000000000000000000,
    0x000000000000000000000000000006188ddb8802ee679f4afd05b9d6e7,
    0xc0f62dd0fd5437dcb5de9985cf75de9c4d98fd870000000000b9d6e7c0,
    0xf62dd0fd5437dcb5de9985cf997640003e659a8000f996d80003e64c50,
    0x000f9931c0003e65648000f9959a0003e65688000f996c40003e657b00,
    0x00f996e40003e65bb0000f996f40003e65bf0000f997040003e65c3000,
    0x0f997140003e65c70000f997240003e65cb0000f997340003e65cf0000,
    0xf997440003e65d30000f997540003e65d70000f997580003e658f0000f,
    0x995aa0003e656c8000f995ba0003e65708000f997680003c727b37eb61,
    0x67c6de20a3481351da7e00a2c9a9bb30b1036d49430c134dcfed386b10,
    0x10784a65afa450d467bb700cc97afef730ef9621eb8d90db1506fd1fe1,
    0xa55b7e53d10ae290da7321e05f7abd8249b333b4300d4460041a58b0d7,
    0x4b4e90ba47e73cc125453d2f2d74534fd31fb09e52f189a0d5d5539c2b,
    0x7ff4dfe3a356b12589b2ded4c98b25e0582aed23bff6aa972c4560ec40,
    0xe67bbcd4e6cec6d49faafe3e8e0cc467dae7e3e7c98cc7e2bc5b46b153,
    0xf637f23f695b0a7d0d04681d914fd56a7a3f16e140000000000001e514]

def setupCaps : Cap := [
    #v[0xab2c2dd0, 0x276aab85, 0x28e720c8, 0xa008166a, 0x8c3cad04, 0xb26ac35e, 0xdb000000, 0x00000000],
    #v[0x10784209, 0x245a31ca, 0x56e33bb3, 0x5340927c, 0x523406c7, 0x05e0934c, 0x9b000000, 0x00000000],
    #v[0x5e57711c, 0xab2b4780, 0x7cd5a4fc, 0xabd29cb1, 0x158aa457, 0x51a9291e, 0xf8000000, 0x00000000],
    #v[0x70652cbe, 0xdc27b9e5, 0xb653c5f3, 0x0ad42082, 0x893ec7bc, 0x76fd0fec, 0x15000000, 0x00000000],
    #v[0xe6445c23, 0x071dd169, 0x1b336055, 0xd87b958e, 0x59926fea, 0xcc18a856, 0x36000000, 0x00000000],
    #v[0xec179eb2, 0x5d9a6b49, 0xf57b898d, 0x92b821e1, 0x94a0c28a, 0x2b75c5f0, 0x26000000, 0x00000000],
    #v[0x344eebff, 0x948114aa, 0x12655b2f, 0xbe856c85, 0xe60392c0, 0xa3032be0, 0x24000000, 0x00000000],
    #v[0xaf3e5edd, 0xc1f9697c, 0x43439d02, 0x7be5d48c, 0x503105e1, 0xc5aea6b6, 0xb2000000, 0x00000000]]

def preimage : List Word := [
    0x00000000, 0x0004cbb2, 0x0000000f, 0x0003fae0, 0x0004cb35, 0x0000000f, 0x0087fd60, 0x0004cb6c,
    0x0000000f, 0x00882800, 0x0004c98a, 0x0000000f, 0x00000000, 0x0004c98e, 0x0000000f, 0xdb8d1806,
    0x0004cac9, 0x0000000f, 0x67ee0288, 0x0004cacd, 0x0000000f, 0x05fd4a9f, 0x0004cad1, 0x0000000f,
    0x0087fd90, 0x0004cb62, 0x0000000f, 0x00000000, 0x0004caf6, 0x0000000f, 0x00000090, 0x0004cb72,
    0x0000000f, 0x00000000, 0x0004cb76, 0x0000000f, 0x00000000, 0x0004cb7a, 0x0000000f, 0x00000000,
    0x0004cb7e, 0x0000000f, 0x00000000, 0x0004cb82, 0x0000000f, 0x00000000, 0x0004cb86, 0x0000000f,
    0x00000000, 0x0004cb8a, 0x0000000f, 0x00000000, 0x0004cb8e, 0x0000000f, 0xdb8d1806, 0x0004cb92,
    0x0000000f, 0x67ee0288, 0x0004cb96, 0x0000000f, 0x05fd4a9f, 0x0004cb9a, 0x0000000f, 0xc0e7d6b9,
    0x0004cb9e, 0x0000000f, 0xfdd02df6, 0x0004cba2, 0x0000000f, 0xb5dc3754, 0x0004cba6, 0x0000000f,
    0xcf8599de, 0x0004cbaa, 0x0000000f, 0x4d9cde75, 0x0004cbae, 0x0000000f, 0x0087fd98, 0x0004cbac,
    0x0000000f, 0x00000000, 0x0004cb1e, 0x0000000f, 0xc0e7d6b9, 0x0004cad5, 0x0000000f, 0xfdd02df6,
    0x0004cad9, 0x0000000f, 0xb5dc3754, 0x0004cadd, 0x0000000f, 0xcf8599de, 0x0004cae1, 0x0000000f,
    0x0003fddc, 0x0004cbb4, 0x0000000f, 0x00000000, 0x00000001, 0xab2c2dd0, 0x276aab85, 0x28e720c8,
    0xa008166a, 0x8c3cad04, 0xb26ac35e, 0xdb000000, 0x00000000, 0x10784209, 0x245a31ca, 0x56e33bb3,
    0x5340927c, 0x523406c7, 0x05e0934c, 0x9b000000, 0x00000000, 0x5e57711c, 0xab2b4780, 0x7cd5a4fc,
    0xabd29cb1, 0x158aa457, 0x51a9291e, 0xf8000000, 0x00000000, 0x70652cbe, 0xdc27b9e5, 0xb653c5f3,
    0x0ad42082, 0x893ec7bc, 0x76fd0fec, 0x15000000, 0x00000000, 0xe6445c23, 0x071dd169, 0x1b336055,
    0xd87b958e, 0x59926fea, 0xcc18a856, 0x36000000, 0x00000000, 0xec179eb2, 0x5d9a6b49, 0xf57b898d,
    0x92b821e1, 0x94a0c28a, 0x2b75c5f0, 0x26000000, 0x00000000, 0x344eebff, 0x948114aa, 0x12655b2f,
    0xbe856c85, 0xe60392c0, 0xa3032be0, 0x24000000, 0x00000000, 0xaf3e5edd, 0xc1f9697c, 0x43439d02,
    0x7be5d48c, 0x503105e1, 0xc5aea6b6, 0xb2000000, 0x00000000, 0x727b37eb, 0x6167c6de, 0x20a34813,
    0x51da7e00, 0xa2c9a9bb, 0x30b1036d, 0x49000000, 0x00000000, 0x430c134d, 0xcfed386b, 0x1010784a,
    0x65afa450, 0xd467bb70, 0x0cc97afe, 0xf7000000, 0x00000000, 0x30ef9621, 0xeb8d90db, 0x1506fd1f,
    0xe1a55b7e, 0x53d10ae2, 0x90da7321, 0xe0000000, 0x00000000, 0x5f7abd82, 0x49b333b4, 0x300d4460,
    0x041a58b0, 0xd74b4e90, 0xba47e73c, 0xc1000000, 0x00000000, 0x25453d2f, 0x2d74534f, 0xd31fb09e,
    0x52f189a0, 0xd5d5539c, 0x2b7ff4df, 0xe3000000, 0x00000000, 0xa356b125, 0x89b2ded4, 0xc98b25e0,
    0x582aed23, 0xbff6aa97, 0x2c4560ec, 0x40000000, 0x00000000, 0xe67bbcd4, 0xe6cec6d4, 0x9faafe3e,
    0x8e0cc467, 0xdae7e3e7, 0xc98cc7e2, 0xbc000000, 0x00000000, 0x5b46b153, 0xf637f23f, 0x695b0a7d,
    0x0d04681d, 0x914fd56a, 0x7a3f16e1, 0x40000000, 0x00000000]

/-- Step 1 on `cd`: the step-2 preimage, `y = x₁₀ … x₁₇`, `h_prev = x₁₈ … x₂₅` and the calldata left; or the
rejection. -/
def step1 (qPrime : QPrime) (cd : List Byte) :
    String ⊕ (List Word × Vector Word 8 × Vector Word 8 × List Byte) :=
  match (receiveFinal (qPrime := qPrime) (f := Spec.keccakF) 0x0003fddc).run ⟨cd, .replicate 32 0⟩ with
  | .ok ((fin, memoryCaps), s) =>
    .inr (fin.words ++ [0, 1] ++ setupCaps.words ++ memoryCaps.words, fin.output, fin.hPrev, s.proof)
  | .error step => .inl step

def Step1 : Prop := ∀ qPrime : QPrime,
  step1 qPrime calldata = .inr (preimage, #v[0x90, 0, 0, 0, 0, 0, 0, 0],
    #v[0xdb8d1806, 0x67ee0288, 0x05fd4a9f, 0xc0e7d6b9, 0xfdd02df6, 0xb5dc3754, 0xcf8599de, 0x4d9cde75],
    calldata.drop 485) ∧
  -- a timestamp padding bit set (the last two bits of byte 284), or the calldata cut short
  step1 qPrime (calldata.mapIdx fun i b => if i = 284 then b ||| 1 else b) = .inl "1b.1" ∧
  step1 qPrime (calldata.take 300) = .inl "malformed proof"

/-- The PoW nonce follows (the harness's `nonce`). -/
def PowNonce : Prop := ∀ qPrime : QPrime,
  (match (sendNonce (qPrime := qPrime) (f := Spec.keccakF)).run' ⟨calldata.drop 485, .replicate 32 0⟩ with
    | .ok n => n == 0x1e514 | .error _ => false) = true

/-- The recorded mark's `h_prev = x₁₈ … x₂₅`. -/
def hPrev : Digest :=
  #v[0xdb8d1806, 0x67ee0288, 0x05fd4a9f, 0xc0e7d6b9, 0xfdd02df6, 0xb5dc3754, 0xcf8599de, 0x4d9cde75]

/-- The decoded `fin`. -/
def fin (qPrime : QPrime) : Final :=
  match (receiveFinal (qPrime := qPrime) (f := id) 0x0003fddc).run' ⟨calldata, .replicate 32 0⟩ with
  | .ok (fin, _) => fin
  | .error _ => ⟨.replicate 32 ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

/-- Algorithm 3b stubbed: it reads nothing and returns the boundary products swapped, so that CloseMemory holds; or
`(1, 1)`. -/
def stub (qPrime : QPrime) (closes : Bool) : SeededChunk (proth120 qPrime id) := fun r _ _ _ =>
  pure (if closes then ((initialEvents.map (L r)).prod, ((fin qPrime).events.map (L r)).prod) else (1, 1), (1, 1))

/-- Algorithm 1b with the stand-in permutation `id`, on `cd`. -/
def run (qPrime : QPrime) (powBits : Nat) (closes : Bool) (expected : Digest) (cd : List Byte) :
    String ⊕ Vector Word 8 :=
  match (terminalStatement (f := id) [] [] 0x0003fddc powBits (stub qPrime closes) expected).run'
      ⟨cd, .replicate 32 0⟩ with
  | .ok y => .inr y
  | .error step => .inl step

def TerminalStatement : Prop := ∀ qPrime : QPrime,
  run qPrime 0 true hPrev calldata = .inr #v[0x90, 0, 0, 0, 0, 0, 0, 0] ∧
  run qPrime 0 true hPrev (calldata ++ [0]) = .inl "malformed proof" ∧
  run qPrime 257 true hPrev calldata = .inl "1b.3" ∧
  run qPrime 0 false hPrev calldata = .inl "8.3" ∧
  run qPrime 0 true (.replicate 8 0) calldata = .inl "1b.6"

end Protocol.Proth120.Checks

module
public import Protocol.Proth120

@[expose] public section

/-! # Known answers: Keccak256 and a new Proth120 transcript

Expected values from outside this Lean, by evaluation in the kernel: Keccak256 of no bytes is `KECCAK_EMPTY`
(`transcript/src/keccak256.rs:270-274`, the standard value); of the words `0, …, 33` (136 bytes: a full block, then a
block of padding only) from the pinned Rust (`av_gkr_compiler@8c24e61e9`), printed by `verifier_formal_verification/kat`
(`keccak_init`). One Keccak-f[1600] takes the kernel about 5 s, so absorbing, drawing and the proof of work are checked
in `Checks/Proth120Absorb.lean`, `Checks/Proth120Draw.lean` and `Checks/Proth120Pow.lean`.

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Protocol.Proth120.Checks
open Fields.Proth120 (QPrime)    -- `proth120 qPrime`: the path, given any proof `qPrime` that `q` is prime

def InitTranscript : Prop := ∀ qPrime : QPrime,
  (proth120 qPrime).transcript.init [] =
    #v[0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
      0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70] ∧
  (proth120 qPrime).transcript.init ((List.range 34).map (BitVec.ofNat 32)) =
    #v[0xc9, 0x3b, 0xbb, 0xca, 0xbb, 0xa7, 0xfd, 0x09, 0xc2, 0x13, 0xa9, 0xff, 0xc8, 0xb2, 0xea, 0xf1,
      0xac, 0x7e, 0x96, 0x0d, 0x3f, 0x76, 0x2a, 0x92, 0xd1, 0x3b, 0x0f, 0x38, 0x93, 0xf9, 0xd0, 0x5b]

end Protocol.Proth120.Checks

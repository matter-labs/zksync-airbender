module
public import Protocol.Proth120

@[expose] public section

/-! # Known answers: the Proth120 protocol's transcript, drawing

Expected values from the pinned Rust (`av_gkr_compiler@8c24e61e9`), printed by `verifier_formal_verification/kat`
(`keccak_draw`: `Keccak256Transcript`'s `draw_random_field_elements` on the seed `[7; 32]`).

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Protocol.Proth120.Checks
open Fields.Proth120 (QPrime)    -- `proth120 qPrime`: the path, given any proof `qPrime` that `q` is prime

def Draw : Prop := ∀ qPrime : QPrime,
  (proth120 qPrime).transcript.drawElements 2 (.replicate 32 7) =
    (#v[5348722727109323841584991208132653582, 7077043143870689137997461900174715720],
      #v[0xc9, 0x52, 0xfd, 0x2a, 0x92, 0x7b, 0x29, 0x51, 0xd4, 0x07, 0xed, 0x62, 0x7c, 0x0a, 0x6b, 0x64,
        0x74, 0x16, 0x99, 0xfa, 0x02, 0x89, 0xfb, 0x17, 0xa6, 0xf5, 0xe3, 0xa2, 0x96, 0xe9, 0xba, 0x52])

end Protocol.Proth120.Checks

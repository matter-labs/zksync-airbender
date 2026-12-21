module
public import Protocol.Proth120

@[expose] public section

/-! # Known answers: the Proth120 protocol's transcript, absorbing

Expected values from the pinned Rust (`av_gkr_compiler@8c24e61e9`), printed by `verifier_formal_verification/kat`
(`keccak_absorb`: `Keccak256Transcript`'s `commit_u32_with_seed` and `commit_extension_field_elements` on the seed
`[7; 32]`).

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Protocol.Proth120.Checks
open Fields.Proth120 (QPrime)    -- `proth120 qPrime`: the path, given any proof `qPrime` that `q` is prime

def Absorb : Prop := ∀ qPrime : QPrime,
  (proth120 qPrime).transcript.absorbWords (.replicate 32 7) [1, 0xdeadbeef] =
    #v[0xaa, 0x95, 0x62, 0x04, 0x2b, 0x56, 0x89, 0x40, 0xa7, 0xee, 0x93, 0xb7, 0x92, 0xc2, 0x2a, 0xdf,
      0xc5, 0x7d, 0x86, 0x3f, 0x6d, 0xbb, 0x94, 0x86, 0x0e, 0x0f, 0xe4, 0xe1, 0x9d, 0xf4, 0xed, 0x89] ∧
  (proth120 qPrime).transcript.absorbElements (.replicate 32 7) [1, (q - 1 : Nat), (2 ^ 120 : Nat)] =
    #v[0x39, 0x8f, 0xed, 0x19, 0x47, 0xf0, 0xb8, 0x07, 0x27, 0x5e, 0x71, 0xca, 0xcb, 0x76, 0xd6, 0x81,
      0x62, 0x64, 0x7d, 0x28, 0xf5, 0xa9, 0xeb, 0x6d, 0xb7, 0xd6, 0xcb, 0x0a, 0x75, 0x27, 0xd3, 0x18]

end Protocol.Proth120.Checks

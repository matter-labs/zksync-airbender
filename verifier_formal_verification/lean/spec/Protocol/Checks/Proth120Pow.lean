module
public import Protocol.Proth120

@[expose] public section

/-! # Known answers: the Proth120 protocol's proof of work

Expected values from the pinned Rust (`av_gkr_compiler@8c24e61e9`), printed by `verifier_formal_verification/kat`
(`keccak_pow`: `Keccak256Transcript`'s `verify_pow`, then `draw_random_field_elements`, on the seed `[7; 32]`).
Nonce 16 gives a digest `00 03 …`: 14 leading zero bits, not 15, a bit count that is not whole bytes
(`keccak256.rs:85-105`).

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Protocol.Proth120.Checks
open Fields.Proth120 (QPrime)    -- `proth120 qPrime`: the path, given any proof `qPrime` that `q` is prime

def ProofOfWork : Prop := ∀ qPrime : QPrime,
  (proth120 qPrime).transcript.powDrawElements 14 16 1 (.replicate 32 7) =
    some (#v[1702059192920349270197110218894633053],
      #v[0x63, 0x47, 0xcd, 0xff, 0x4a, 0x69, 0x5d, 0xcd, 0x57, 0xb5, 0x9c, 0x0f, 0x86, 0x68, 0x68, 0x6b,
        0x82, 0x3e, 0xc5, 0x62, 0x88, 0x91, 0x0c, 0xc3, 0x76, 0x87, 0xda, 0xda, 0xf4, 0xfc, 0x8e, 0xe4]) ∧
  (proth120 qPrime).transcript.powDrawElements 15 16 1 (.replicate 32 7) = none

end Protocol.Proth120.Checks

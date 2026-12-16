module
public import Protocol.Core
public import Protocol.BabyBear
public import Protocol.Proth120
public import Protocol.Alg08_CloseMemory
public import Protocol.Alg09_UpdateProgramHistory
public import Protocol.Alg01b_TerminalStatement
public import Protocol.Checks.BabyBear
public import Protocol.Checks.Proth120
public import Protocol.Checks.Proth120Absorb
public import Protocol.Checks.Proth120Draw
public import Protocol.Checks.Proth120Pow
public import Protocol.Checks.Alg01b_TerminalStatement

@[expose] public section

/-! # The verifier algorithms of the protocol appendix, as the code runs them

An exact, behaviour-only encoding (no soundness) of the zksync-airbender protocol appendix
(`spec/top-down/10alpha protocol_appendix (no sound).md`, reference implementation `av_gkr_compiler@8c24e61e9`), for
both protocols: BabyBear (the RISC-V verifier binaries, Algorithm 1a) and Proth120 (the L1 verifier, Algorithm 1b).
Each algorithm reads as the appendix, step by step: every line ends with its step id, every rejection names it.
Where the code differs from the appendix the Lean follows the code, marked `-- code:`.
Step tags are `alg.step[.mode.substep]` (e.g. "9.2.base.1"); "malformed proof" is the only rejection that is not a step.

Reading order:
- `spec/Fields/BabyBear/Defs.lean`, `spec/Fields/Proth120/Defs.lean` (library `Fields`): the two fields, BabyBear's
  quartic extension `E4` and the prime field of `q = 7·2^120 + 1`; `Fields/BabyBear.lean`, `Fields/Proth120.lean`:
  their Mathlib `Field`s, given proofs of the claims `E4.FieldLaws` and `QPrime` (`q` prime): the proving paths
  take them, `babyBear laws` and `proth120 qPrime`.
- `Protocol/Core.lean`: the language. A `ProvingPath` is one proving path (a Mathlib field with decidable equality,
  proof encoding, transcript); a `Verifier path` reads the proof, keeps the transcript, rejects at a step.
- `Protocol/BabyBear.lean`, `Protocol/Proth120.lean`: the two proving paths (appendix, "Fiat–Shamir challenges"), with
  the Blake2s compression and the Keccak-f[1600] permutation as parameters.
- `Protocol/Alg08_CloseMemory.lean`, `Protocol/Alg09_UpdateProgramHistory.lean`: Algorithms 8 and 9.
- `Protocol/Alg01b_TerminalStatement.lean`: Algorithm 1b (Algorithm 3b, SeededChunk, an argument for now).
- `Protocol/Checks/`: known answers, each from the pinned Rust or a standard, as claims (proven by evaluation in the
  kernel, in `proof/Proof/Protocol/Checks/`). -/

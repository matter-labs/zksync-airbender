module
public import Protocol.Checks.Alg01b_TerminalStatement
public import Proof.Fields.Proth120.Proofs

@[expose] public section

/-! # Algorithm 1b's known answers, by evaluation in the kernel (`q` proven prime) -/

namespace Protocol.Proth120.Checks
open Fields.Proth120 (forall_qPrime)

-- one `decide` per conjunct: their `Decidable` instances together exceed instance search's size limit
theorem step_1 : Step1 := @forall_qPrime _ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem pow_nonce : PowNonce := @forall_qPrime _ (by decide +kernel)
theorem terminal_statement : TerminalStatement := @forall_qPrime _ (by decide +kernel)

end Protocol.Proth120.Checks

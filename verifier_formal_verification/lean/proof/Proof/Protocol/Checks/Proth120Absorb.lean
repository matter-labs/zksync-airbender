module
public import Protocol.Checks.Proth120Absorb
public import Proof.Fields.Proth120.Proofs

@[expose] public section

/-! # `spec/Protocol/Checks/Proth120Absorb.lean`'s known answers, by evaluation in the kernel (`q` proven prime) -/

namespace Protocol.Proth120.Checks

theorem absorb : Absorb := @Fields.Proth120.forall_qPrime _ (by decide +kernel)

end Protocol.Proth120.Checks

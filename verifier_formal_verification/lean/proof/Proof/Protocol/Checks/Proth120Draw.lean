module
public import Protocol.Checks.Proth120Draw
public import Proof.Fields.Proth120.Proofs

@[expose] public section

/-! # `spec/Protocol/Checks/Proth120Draw.lean`'s known answers, by evaluation in the kernel (`q` proven prime) -/

namespace Protocol.Proth120.Checks

theorem draw : Draw := @Fields.Proth120.forall_qPrime _ (by decide +kernel)

end Protocol.Proth120.Checks

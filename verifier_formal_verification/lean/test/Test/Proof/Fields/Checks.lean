module
public import Test.Fields.Checks
public import Proof.Fields.BabyBear.Proofs
public import Proof.Fields.Proth120.Proofs

@[expose] public section

/-! # The fields' known answers, by evaluation in the kernel at the proven laws -/

namespace Fields.Checks

theorem babyBear : BabyBear := @BabyBear.E4.forall_fieldLaws _ (by decide +kernel)
theorem proth120 : Proth120 := @Proth120.forall_qPrime _ (by decide +kernel)

end Fields.Checks

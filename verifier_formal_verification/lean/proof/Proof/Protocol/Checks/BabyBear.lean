module
public import Protocol.Checks.BabyBear
public import Proof.Fields.BabyBear.Proofs

@[expose] public section

/-! # The BabyBear protocol's known answers, by evaluation in the kernel (at the proven field laws) -/

namespace Protocol.BabyBear.Checks
open Fields.BabyBear.E4 (forall_fieldLaws)

theorem montgomery : Montgomery := by unfold Montgomery; decide +kernel
theorem e4_arithmetic : E4Arithmetic := by unfold E4Arithmetic; decide +kernel
theorem blake2s_10 : Blake2s10 := by unfold Blake2s10; decide +kernel
theorem init_absorb : InitAbsorb := @forall_fieldLaws _ (by decide +kernel)
theorem draw : Draw := @forall_fieldLaws _ (by decide +kernel)
theorem draw_skip : DrawSkip := by unfold DrawSkip; decide +kernel
theorem proof_of_work : ProofOfWork := @forall_fieldLaws _ (by decide +kernel)
theorem close_memory : CloseMemory := @forall_fieldLaws _ (by decide +kernel)
theorem end_params_hash : EndParamsHash := by unfold EndParamsHash; decide +kernel
theorem update_program_history : UpdateProgramHistory := @forall_fieldLaws _ (by decide +kernel)

end Protocol.BabyBear.Checks

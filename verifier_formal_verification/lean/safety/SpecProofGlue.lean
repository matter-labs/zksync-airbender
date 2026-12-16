import Proof.RV.FinalPlain
import Proof.RV.FinalMop
import Proof.Deleg
import Proof.Checks.Images
import Proof.Checks.Delegations
import Proof.Checks.Keccak
import Proof.Equiv.Checks
import Proof.Equiv.Decode
import Proof.Equiv.Final
import Proof.Sail.InterpreterMachine
import Proof.Fields.Checks
import Proof.Protocol.Checks.BabyBear
import Proof.Protocol.Checks.Proth120
import Proof.Protocol.Checks.Proth120Absorb
import Proof.Protocol.Checks.Proth120Draw
import Proof.Protocol.Checks.Proth120Pow
import Proof.Protocol.Checks.Alg01b_TerminalStatement

/-! # Spec/proof glue: every claim of the spec, proven

One theorem per claim of the spec (`SpecProofSplit.lean`, rule R-complete: a `Prop`-valued spec constant without
parameters, or one of `Trust.appliedClaims`), named `Claim.` followed by the claim's name, whose statement is the claim
itself and whose proof is the proof module's theorem; then the axioms it depends on (`#guard_msgs` fails the build if
they change; R-complete also requires the standard axioms only). Nothing else goes here: the statements are read in
`spec/`, the proofs are not read. `comparator/gen.sh` generates `comparator/Challenge.lean` and
`comparator/comparator.json` (`lake comparator`, `independent-verify.sh`) from the `theorem` lines of this file: a
statement stays on the `theorem` line, the proof may follow on the next. -/

-- `spec/Machine/Theorems.lean`
theorem Claim.RV.ProgramCorrect : RV.ProgramCorrect := RV.program_correct
/-- info: 'Claim.RV.ProgramCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.ProgramCorrect
theorem Claim.RV.ProgramCorrectMop : RV.ProgramCorrectMop := RV.program_correct_mop
/-- info: 'Claim.RV.ProgramCorrectMop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.ProgramCorrectMop

-- `spec/Machine/DelegationRuns.lean`
theorem Claim.RV.BlakeCompressRun : RV.BlakeCompressRun := RV.blake_compress_run
/-- info: 'Claim.RV.BlakeCompressRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.BlakeCompressRun
theorem Claim.RV.BlakeHashRun : RV.BlakeHashRun := RV.blake_hash_run
/-- info: 'Claim.RV.BlakeHashRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.BlakeHashRun
theorem Claim.RV.BlakeGRun : RV.BlakeGRun := RV.blake_g_run
/-- info: 'Claim.RV.BlakeGRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.BlakeGRun
theorem Claim.RV.BlakeCompressRun10 : RV.BlakeCompressRun10 := RV.blake_compress_run10
/-- info: 'Claim.RV.BlakeCompressRun10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.BlakeCompressRun10
theorem Claim.RV.BlakeHashRun10 : RV.BlakeHashRun10 := RV.blake_hash_run10
/-- info: 'Claim.RV.BlakeHashRun10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.BlakeHashRun10
theorem Claim.RV.BlakeGRun10 : RV.BlakeGRun10 := RV.blake_g_run10
/-- info: 'Claim.RV.BlakeGRun10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.BlakeGRun10
theorem Claim.RV.KeccakSpecial5Run : RV.KeccakSpecial5Run := RV.keccak_special5_run
/-- info: 'Claim.RV.KeccakSpecial5Run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.KeccakSpecial5Run
theorem Claim.RV.KeccakF1600Run : RV.KeccakF1600Run := RV.keccak_f1600_run
/-- info: 'Claim.RV.KeccakF1600Run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.KeccakF1600Run
theorem Claim.RV.CallsRun : RV.CallsRun := RV.calls_run
/-- info: 'Claim.RV.CallsRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.CallsRun

-- `spec/Machine/Delegations.lean`
theorem Claim.RV.Delegation.BlakeRoundOneHotClaim : RV.Delegation.BlakeRoundOneHotClaim :=
  RV.Delegation.blake_round_one_hot
/-- info: 'Claim.RV.Delegation.BlakeRoundOneHotClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Delegation.BlakeRoundOneHotClaim

-- `spec/Machine/Vectors.lean`
theorem Claim.RV.Blake2sTestVector : RV.Blake2sTestVector := RV.blake2s_test_vector
/-- info: 'Claim.RV.Blake2sTestVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Blake2sTestVector
theorem Claim.RV.KeccakTestVector : RV.KeccakTestVector := RV.keccak_test_vector
/-- info: 'Claim.RV.KeccakTestVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.KeccakTestVector
theorem Claim.RV.KeccakSlotTable : RV.KeccakSlotTable := RV.keccak_slot_table
/-- info: 'Claim.RV.KeccakSlotTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.KeccakSlotTable
theorem Claim.RV.StandardVectors : RV.StandardVectors := RV.standard_vectors
/-- info: 'Claim.RV.StandardVectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.StandardVectors

-- `spec/Machine/Checks.lean`
theorem Claim.RV.Checks.ImageRuns : RV.Checks.ImageRuns := RV.Checks.image_runs
/-- info: 'Claim.RV.Checks.ImageRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Checks.ImageRuns
theorem Claim.RV.Checks.ImageMopRuns : RV.Checks.ImageMopRuns := RV.Checks.image_mop_runs
/-- info: 'Claim.RV.Checks.ImageMopRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Checks.ImageMopRuns
theorem Claim.RV.Checks.BlakeRound : RV.Checks.BlakeRound := RV.Checks.blake_round
/-- info: 'Claim.RV.Checks.BlakeRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Checks.BlakeRound
theorem Claim.RV.Checks.BlakeHash : RV.Checks.BlakeHash := RV.Checks.blake_hash
/-- info: 'Claim.RV.Checks.BlakeHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Checks.BlakeHash
theorem Claim.RV.Checks.BlakeG : RV.Checks.BlakeG := RV.Checks.blake_g
/-- info: 'Claim.RV.Checks.BlakeG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Checks.BlakeG
theorem Claim.RV.Checks.Bigint : RV.Checks.Bigint := RV.Checks.bigint
/-- info: 'Claim.RV.Checks.Bigint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Checks.Bigint
theorem Claim.RV.Checks.Keccak : RV.Checks.Keccak := RV.Checks.keccak
/-- info: 'Claim.RV.Checks.Keccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.RV.Checks.Keccak

-- `spec/Machine/SailAgreement/Checks.lean`
theorem Claim.Airbender.MachineChecks.regular : Airbender.MachineChecks .regular := Airbender.machine_checks
/-- info: 'Claim.Airbender.MachineChecks.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Airbender.MachineChecks.regular

-- `spec/Machine/SailAgreement/Theorems.lean`
theorem Claim.Airbender.DecodeIsSail : Airbender.DecodeIsSail := Proof.Equiv.decode_is_sail
/-- info: 'Claim.Airbender.DecodeIsSail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Airbender.DecodeIsSail
theorem Claim.Airbender.StepIsAirbender : Airbender.StepIsAirbender := Proof.Equiv.step_is_airbender
/-- info: 'Claim.Airbender.StepIsAirbender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Airbender.StepIsAirbender
theorem Claim.Airbender.ProgramCorrect : Airbender.ProgramCorrect := Proof.Equiv.program_correct_airbender
/-- info: 'Claim.Airbender.ProgramCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Airbender.ProgramCorrect
theorem Claim.Airbender.ProgramCorrectMop : Airbender.ProgramCorrectMop := Proof.Equiv.program_correct_airbender_mop
/-- info: 'Claim.Airbender.ProgramCorrectMop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Airbender.ProgramCorrectMop

-- `spec/Machine/SailAgreement/Interpreter.lean`
theorem Claim.Airbender.RunSailSimulationClaim : Airbender.RunSailSimulationClaim :=
  Proof.Interpreter.run_sail_simulation
/-- info: 'Claim.Airbender.RunSailSimulationClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Airbender.RunSailSimulationClaim
theorem Claim.Airbender.MachineRunIsSequentialClaim : Airbender.MachineRunIsSequentialClaim :=
  Proof.Interpreter.machine_run_is_sequential
/-- info: 'Claim.Airbender.MachineRunIsSequentialClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Airbender.MachineRunIsSequentialClaim

-- `spec/Fields/BabyBear.lean`, `spec/Fields/Proth120.lean`
theorem Claim.Fields.BabyBear.PPrime : Fields.BabyBear.PPrime := Fields.BabyBear.p_prime
/-- info: 'Claim.Fields.BabyBear.PPrime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Fields.BabyBear.PPrime
theorem Claim.Fields.BabyBear.E4.FieldLaws : Fields.BabyBear.E4.FieldLaws := Fields.BabyBear.E4.field_laws
/-- info: 'Claim.Fields.BabyBear.E4.FieldLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Fields.BabyBear.E4.FieldLaws
theorem Claim.Fields.Proth120.QPrime : Fields.Proth120.QPrime := Fields.Proth120.q_prime
/-- info: 'Claim.Fields.Proth120.QPrime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Fields.Proth120.QPrime

-- `spec/Fields/Checks.lean`
theorem Claim.Fields.Checks.BabyBear : Fields.Checks.BabyBear := Fields.Checks.babyBear
/-- info: 'Claim.Fields.Checks.BabyBear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Fields.Checks.BabyBear
theorem Claim.Fields.Checks.Proth120 : Fields.Checks.Proth120 := Fields.Checks.proth120
/-- info: 'Claim.Fields.Checks.Proth120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Fields.Checks.Proth120

-- `spec/Protocol/Checks/BabyBear.lean`
theorem Claim.Protocol.BabyBear.Checks.Montgomery : Protocol.BabyBear.Checks.Montgomery :=
  Protocol.BabyBear.Checks.montgomery
/-- info: 'Claim.Protocol.BabyBear.Checks.Montgomery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.Montgomery
theorem Claim.Protocol.BabyBear.Checks.E4Arithmetic : Protocol.BabyBear.Checks.E4Arithmetic :=
  Protocol.BabyBear.Checks.e4_arithmetic
/-- info: 'Claim.Protocol.BabyBear.Checks.E4Arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.E4Arithmetic
theorem Claim.Protocol.BabyBear.Checks.Blake2s10 : Protocol.BabyBear.Checks.Blake2s10 :=
  Protocol.BabyBear.Checks.blake2s_10
/-- info: 'Claim.Protocol.BabyBear.Checks.Blake2s10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.Blake2s10
theorem Claim.Protocol.BabyBear.Checks.InitAbsorb : Protocol.BabyBear.Checks.InitAbsorb :=
  Protocol.BabyBear.Checks.init_absorb
/-- info: 'Claim.Protocol.BabyBear.Checks.InitAbsorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.InitAbsorb
theorem Claim.Protocol.BabyBear.Checks.Draw : Protocol.BabyBear.Checks.Draw := Protocol.BabyBear.Checks.draw
/-- info: 'Claim.Protocol.BabyBear.Checks.Draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.Draw
theorem Claim.Protocol.BabyBear.Checks.DrawSkip : Protocol.BabyBear.Checks.DrawSkip :=
  Protocol.BabyBear.Checks.draw_skip
/-- info: 'Claim.Protocol.BabyBear.Checks.DrawSkip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.DrawSkip
theorem Claim.Protocol.BabyBear.Checks.ProofOfWork : Protocol.BabyBear.Checks.ProofOfWork :=
  Protocol.BabyBear.Checks.proof_of_work
/-- info: 'Claim.Protocol.BabyBear.Checks.ProofOfWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.ProofOfWork
theorem Claim.Protocol.BabyBear.Checks.CloseMemory : Protocol.BabyBear.Checks.CloseMemory :=
  Protocol.BabyBear.Checks.close_memory
/-- info: 'Claim.Protocol.BabyBear.Checks.CloseMemory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.CloseMemory
theorem Claim.Protocol.BabyBear.Checks.EndParamsHash : Protocol.BabyBear.Checks.EndParamsHash :=
  Protocol.BabyBear.Checks.end_params_hash
/-- info: 'Claim.Protocol.BabyBear.Checks.EndParamsHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.EndParamsHash
theorem Claim.Protocol.BabyBear.Checks.UpdateProgramHistory : Protocol.BabyBear.Checks.UpdateProgramHistory :=
  Protocol.BabyBear.Checks.update_program_history
/-- info: 'Claim.Protocol.BabyBear.Checks.UpdateProgramHistory' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.BabyBear.Checks.UpdateProgramHistory

-- `spec/Protocol/Checks/Proth120.lean`
theorem Claim.Protocol.Proth120.Checks.InitTranscript : Protocol.Proth120.Checks.InitTranscript :=
  Protocol.Proth120.Checks.init_transcript
/-- info: 'Claim.Protocol.Proth120.Checks.InitTranscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.Proth120.Checks.InitTranscript

-- `spec/Protocol/Checks/Proth120Absorb.lean`
theorem Claim.Protocol.Proth120.Checks.Absorb : Protocol.Proth120.Checks.Absorb := Protocol.Proth120.Checks.absorb
/-- info: 'Claim.Protocol.Proth120.Checks.Absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.Proth120.Checks.Absorb

-- `spec/Protocol/Checks/Proth120Draw.lean`
theorem Claim.Protocol.Proth120.Checks.Draw : Protocol.Proth120.Checks.Draw := Protocol.Proth120.Checks.draw
/-- info: 'Claim.Protocol.Proth120.Checks.Draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.Proth120.Checks.Draw

-- `spec/Protocol/Checks/Proth120Pow.lean`
theorem Claim.Protocol.Proth120.Checks.ProofOfWork : Protocol.Proth120.Checks.ProofOfWork :=
  Protocol.Proth120.Checks.proof_of_work
/-- info: 'Claim.Protocol.Proth120.Checks.ProofOfWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.Proth120.Checks.ProofOfWork

-- `spec/Protocol/Checks/Alg01b_TerminalStatement.lean`
theorem Claim.Protocol.Proth120.Checks.Step1 : Protocol.Proth120.Checks.Step1 := Protocol.Proth120.Checks.step_1
/-- info: 'Claim.Protocol.Proth120.Checks.Step1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.Proth120.Checks.Step1
theorem Claim.Protocol.Proth120.Checks.PowNonce : Protocol.Proth120.Checks.PowNonce :=
  Protocol.Proth120.Checks.pow_nonce
/-- info: 'Claim.Protocol.Proth120.Checks.PowNonce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.Proth120.Checks.PowNonce
theorem Claim.Protocol.Proth120.Checks.TerminalStatement : Protocol.Proth120.Checks.TerminalStatement :=
  Protocol.Proth120.Checks.terminal_statement
/-- info: 'Claim.Protocol.Proth120.Checks.TerminalStatement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Claim.Protocol.Proth120.Checks.TerminalStatement

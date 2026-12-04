import Slop.RV.FinalPlain
import Slop.RV.FinalMop
import Slop.Deleg
import Slop.Equiv.Decode
import Slop.Equiv.Final
import Slop.Sail.InterpreterMachine

/-! Run by `verify.sh` (`lake env lean check/Audit.lean`): each final theorem proves its `human/` statement (the
`example` does not elaborate otherwise), and `#print axioms` for each; `verify.sh` requires one report per
`#print axioms`, standard axioms only. A new final theorem goes here. -/

-- Our spec (`Human/Theorems.lean`, `Human/DelegationRuns.lean`, `Human/Delegations.lean`, `Human/Vectors.lean`)
example : RV.ProgramCorrect := RV.program_correct
#print axioms RV.program_correct
example : RV.ProgramCorrectMop := RV.program_correct_mop
#print axioms RV.program_correct_mop
example : RV.BlakeCompressRun := RV.blake_compress_run
#print axioms RV.blake_compress_run
example : RV.BlakeHashRun := RV.blake_hash_run
#print axioms RV.blake_hash_run
example : RV.BlakeGRun := RV.blake_g_run
#print axioms RV.blake_g_run
example : RV.BlakeCompressRun10 := RV.blake_compress_run10
#print axioms RV.blake_compress_run10
example : RV.BlakeHashRun10 := RV.blake_hash_run10
#print axioms RV.blake_hash_run10
example : RV.BlakeGRun10 := RV.blake_g_run10
#print axioms RV.blake_g_run10
example : RV.KeccakSpecial5Run := RV.keccak_special5_run
#print axioms RV.keccak_special5_run
example : RV.KeccakF1600Run := RV.keccak_f1600_run
#print axioms RV.keccak_f1600_run
example : RV.CallsRun := RV.calls_run
#print axioms RV.calls_run
example : RV.Delegation.BlakeRoundOneHotClaim := RV.Delegation.blake_round_one_hot
#print axioms RV.Delegation.blake_round_one_hot
example : RV.StandardVectors := RV.standard_vectors
#print axioms RV.standard_vectors

-- Our spec vs Sail (`HumanSail/Theorems.lean`, `HumanSail/Interpreter.lean`)
example : Airbender.DecodeIsSail := Slop.Equiv.decode_is_sail
#print axioms Slop.Equiv.decode_is_sail
example : Airbender.StepIsAirbender := Slop.Equiv.step_is_airbender
#print axioms Slop.Equiv.step_is_airbender
example : Airbender.ProgramCorrect := Slop.Equiv.program_correct_airbender
#print axioms Slop.Equiv.program_correct_airbender
example : Airbender.ProgramCorrectMop := Slop.Equiv.program_correct_airbender_mop
#print axioms Slop.Equiv.program_correct_airbender_mop
example : Airbender.RunSailSimulationClaim := Slop.Interpreter.run_sail_simulation
#print axioms Slop.Interpreter.run_sail_simulation
example : Airbender.MachineRunIsSequentialClaim := Slop.Interpreter.machine_run_is_sequential
#print axioms Slop.Interpreter.machine_run_is_sequential

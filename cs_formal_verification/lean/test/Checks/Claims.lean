import Proven.Final.Compiler.MulDivCompleteness
import Proven.Final.Compiler.SubwordCompleteness
import Proven.Final.Compiler.ShiftCompleteness
import Proven.Final.Compiler.JumpCompleteness
import Proven.Final.Compiler.WordMemoryCompleteness
import Proven.Final.Compiler.AddSubCompleteness
import Proven.Final.Compiler.StandaloneCompleteness
import Proven.Final.Compiler.LegacyCompleteness
import Proven.Final.Compiler.SplitCompleteness
import Proven.Final.Compiler.WorkerCompleteness
import Proven.Final.Trace.UnifiedReduced.Proth120Inline
import Proven.Final.Trace.UnifiedReduced.BabyBearCompleteness
import Proven.Final.Trace.UnifiedReduced.Proth120Completeness
import Proven.Final.Circuits.UnifiedReduced.Modular
import Proven.Final.Trace.UnifiedReduced.Proth120Padding
import Proven.Final.Trace.UnifiedReduced.Proth120NativeTrace
import Proven.Final.Circuits.UnifiedReduced.Proth120Input
import Proven.Final.Circuits.UnifiedReduced.Proth120Artifact
import Proven.Final.Circuits.UnifiedReduced.Proth120Clock
import Proven.Final.Circuits.UnifiedReduced.Proth120Execution
import Proven.Final.Circuits.UnifiedReduced.Proth120Modular
import Proven.Final.Circuits.UnifiedReduced.Proth120Native
import Proven.Final.Circuits.UnifiedReduced.Proth120NativeStep
import Proven.Final.Trace.UnifiedReduced.Proth120Trace
import Proven.Final.Circuits.UnifiedReduced.Proth120Windows
import Proven.Final.Circuits.UnifiedReduced.Proth120Witness
import Proven.Final.Compiler.WorkerCertificates
import Proven.Final.Compiler.WorkerSelectors
import Proven.Final.Compiler.WorkerArithmetic
import Proven.Final.Trace.Machine.Witnesses
import Proven.Final.ISA.NativeTargets
import Proven.Final.ISA.WholeRun
import Proven.Final.ISA.Interpreter
import Proven.Final.ISA.MachineTargets
import Proven.Final.Compiler.NativeMachine
import Proven.Final.Compiler.LookupSelectors
import Proven.Final.Compiler.Arithmetic
import Proven.Final.Trace.Machine.CodeWindows
import Proven.Final.ISA.ValidUse
import Proven.Final.Trace.Machine.Segmentation
import Proven.Final.Helpers.Context.PaddingBoundary
import Proven.Final.Trace.Machine.Padding
import Proven.Final.Trace.Machine.Unrolled
import Proven.Final.Trace.Machine.Unified
import Proven.Final.Circuits.Blake2Round.Mask
import Proven.Final.ISA.DelegationBranches
import Proven.Final.Circuits.InitsTeardowns.NativeProducts
import Proven.Final.Compiler.Theorems
import Proven.Final.Helpers.Context.VerifierBoundary.Theorems
import Checks.Restatements
import Proven.Final.Circuits.Bigint.Setup
import Proven.Final.Circuits.Blake2G.Setup
import Proven.Final.Circuits.Keccak.Setup
import Proven.Final.Compiler.WorkerSetup
import Proven.Final.Compiler.FixedRows
-- Each final theorem (proven/Proven/Final) proves the statement of the same name in human/ (UpperCamelCase).
import Proven.Final.Circuits.AddSub.RVTheorems
import Proven.Final.Circuits.Bigint.RVTheorems
import Proven.Final.Circuits.Blake2G.Theorems
import Proven.Final.Circuits.InitsTeardowns.Theorems
import Proven.Final.Circuits.JumpBranchSlt.RVTheorems
import Proven.Final.Circuits.MulDiv.RVTheorems
import Proven.Final.Circuits.ShiftBinop.RVTheorems
import Proven.Final.Circuits.SubwordMemory.RVTheorems
import Proven.Final.Circuits.WordMemory.RVTheorems
import Proven.Final.Trace.UnifiedReduced.RVTheorems
import Proven.Final.Trace.RVSoundness
import Proven.Final.Helpers.Context.PCState.Theorems
import Proven.Final.ISA.Theorems
import Proven.Final.ISA.DelegationRuns
import Proven.Final.ISA.Vectors
import Proven.Final.Trace.Delegation.RVTheorems
import Proven.Final.Trace.Families.AddSub.RVTheorems
import Proven.Final.Trace.Families.JumpBranchSlt.RVTheorems
import Proven.Final.Trace.Families.MulDiv.RVTheorems
import Proven.Final.Trace.Families.ShiftBinop.RVTheorems
import Proven.Final.Trace.Families.SubwordMemory.RVTheorems
import Proven.Final.Trace.ZeroTimestamp
import Proven.Final.Trace.WritesRangeChecked
import Proven.Final.Trace.TeardownBounds
import Proven.Final.Trace.Workers.Bigint.RVTheorems
import Proven.Final.Trace.Workers.Blake2G.RVTheorems
import Proven.Final.Trace.Workers.Blake2Round.RVTheorems
import Proven.Final.Trace.Workers.Keccak.RVTheorems
import Proven.Final.Trace.Workers.KeccakSplit.RVTheorems
import Human.Circuits.AddSub.RVTheorems
import Human.Circuits.Bigint.RVTheorems
import Human.Circuits.Blake2G.Theorems
import Human.Circuits.InitsTeardowns.Theorems
import Human.Circuits.JumpBranchSlt.RVTheorems
import Human.Helpers.Context.PCState.Theorems
import Human.ISA.Sail.Theorems
import Human.Trace.Delegation.RVTheorems
import Human.Trace.Families.AddSub.RVTheorems
import Human.Trace.Families.JumpBranchSlt.RVTheorems
import Human.Trace.Families.MulDiv.RVTheorems
import Human.Trace.Families.ShiftBinop.RVTheorems
import Human.Trace.Families.SubwordMemory.RVTheorems
import Human.Trace.ZeroTimestamp
import Human.Trace.WritesRangeChecked
import Human.Trace.TeardownBounds
import Human.Trace.Workers.Bigint.RVTheorems
import Human.Trace.Workers.Blake2G.RVTheorems
import Human.Trace.Workers.Blake2Round.RVTheorems
import Human.Trace.Workers.Keccak.RVTheorems
import Human.Trace.Workers.KeccakSplit.RVTheorems
-- callers1: RV delegation caller claims
import Proven.Final.Circuits.AddSub.RVCallerTheorems
import Proven.Final.Trace.Delegation.RVCallerTheorems
import Human.Circuits.AddSub.RVCallerTheorems
import Human.Trace.Delegation.RVCallerTheorems
import Proven.Final.Trace.UnifiedReduced.RVCallerTheorems
import Human.Trace.UnifiedReduced.RVCallerTheorems
-- P3.1: each imported artifact is the meaning of its transcription
import Proven.Final.Circuits.AddSub.Artifact
import Proven.Final.Circuits.Bigint.Artifact
import Proven.Final.Circuits.Blake2G.Artifact
import Proven.Final.Circuits.Blake2Round.Artifact
import Proven.Final.Circuits.InitsTeardowns.Artifact
import Proven.Final.Circuits.InitsTeardowns.UnifiedArtifact
import Proven.Final.Circuits.JumpBranchSlt.Artifact
import Proven.Final.Circuits.Keccak.Artifact
import Proven.Final.Circuits.KeccakSplit.Chi5.Artifact
import Proven.Final.Circuits.KeccakSplit.ColumnParity.Artifact
import Proven.Final.Circuits.KeccakSplit.ThetaRho.Artifact
import Proven.Final.Circuits.MulDiv.Artifact
import Proven.Final.Circuits.ShiftBinop.Artifact
import Proven.Final.Circuits.SubwordMemory.Artifact
import Proven.Final.Circuits.UnifiedReduced.Artifact
import Proven.Final.Circuits.WordMemory.Artifact
import Proven.Final.Import.Columns
import Proven.Final.Import.Theorems
import Human.Import.Theorems
-- P4.2 non-vacuity: the claims' assumptions can be met
import Proven.Final.Trace.Satisfiable.Pools
import Proven.Final.Trace.Satisfiable.Pooled
import Proven.Final.Trace.Satisfiable.Families
import Proven.Final.Trace.Satisfiable.Unified
import Proven.Final.Trace.Satisfiable.Blake2G
import Proven.Final.Trace.Satisfiable.Keccak
import Proven.Final.Trace.Satisfiable.KeccakSplit
import Proven.Final.Trace.Satisfiable.Blake2Round
import Proven.Final.Trace.Satisfiable.UnifiedCallers
import Proven.Final.Trace.Satisfiable.UnifiedPreparedCallers
import Proven.Final.Trace.Satisfiable.Callers
import Proven.Final.Trace.Satisfiable.UnifiedHashCallers
import Proven.Final.Trace.Satisfiable.DelegationHashCallers
import Proven.Final.Trace.Satisfiable.UnifiedRoundCallers
import Proven.Final.Compiler.MemoryPorts
import Proven.Final.Compiler.PaddedNativeMachine
import Proven.Final.Compiler.WorkerMemoryPorts
import Proven.Final.Compiler.MemoryComposition
import Proven.Final.Compiler.CertificateMemory
import Proven.Final.Compiler.PermutationMachine

import Proven.Final.Circuits.InitsTeardowns.SharedArtifact
import Proven.Final.Circuits.Blake2Round.Setup
import Proven.Final.Circuits.KeccakSplit.ColumnParity.Setup
import Proven.Final.Circuits.KeccakSplit.ThetaRho.Setup
import Proven.Final.Circuits.KeccakSplit.Chi5.Setup

example : Airbender.AddSub.RVSoundnessClaim := @Airbender.AddSub.rv_soundness
example : Airbender.Bigint.Memory.RVAddressesSoundnessClaim := @Airbender.Bigint.Memory.rv_addresses_soundness
example : Airbender.Blake2G.SoundnessClaim := @Airbender.Blake2G.soundness
example : Airbender.JumpBranchSlt.Comparison.RVSoundnessClaim := @Airbender.JumpBranchSlt.Comparison.rv_soundness
example : Airbender.JumpBranchSlt.Branch.RVSoundnessClaim := @Airbender.JumpBranchSlt.Branch.rv_soundness
example : Airbender.JumpBranchSlt.Jump.RVSoundnessClaim := @Airbender.JumpBranchSlt.Jump.rv_soundness
example : Airbender.MulDiv.RVSoundnessClaim := @Airbender.MulDiv.rv_soundness
example : Airbender.ShiftBinop.RVSoundnessClaim := @Airbender.ShiftBinop.rv_soundness
example : Airbender.SubwordMemory.RVSoundnessClaim := @Airbender.SubwordMemory.rv_soundness
example : Airbender.WordMemory.RVSoundnessClaim := @Airbender.WordMemory.rv_soundness
example : Airbender.PCState.OutgoingBoundsClaim := @Airbender.PCState.outgoing_bounds
example : Airbender.DecodeIsSailClaim := @Airbender.decode_is_sail
example : Airbender.StepIsAirbenderClaim := @Airbender.step_is_airbender
example : Airbender.MachineChecksClaim := @Airbender.machine_checks_claim
example : RV.CallsRun := @RV.calls_run
example : RV.BlakeCompressRun := @RV.blake_compress_run
example : RV.BlakeHashRun := @RV.blake_hash_run
example : RV.BlakeCompressRun10 := @RV.blake_compress_run10
example : RV.BlakeHashRun10 := @RV.blake_hash_run10
example : RV.BlakeGRun := @RV.blake_g_run
example : RV.BlakeGRun10 := @RV.blake_g_run10
example : RV.KeccakSpecial5Run := @RV.keccak_special5_run
example : RV.KeccakF1600Run := @RV.keccak_f1600_run
example : RV.StandardVectors := @RV.standard_vectors
example : Airbender.Delegation.RVNativeMemoryExecutionClaim := @Airbender.Delegation.rv_native_memory_execution
example : Airbender.Delegation.RVOperationMemorySoundnessClaim := @Airbender.Delegation.rv_operation_memory_soundness
example : Airbender.Delegation.RVMemorySoundnessClaim := @Airbender.Delegation.rv_memory_soundness
example : Airbender.Trace.RVAirbenderSoundnessClaim := @Airbender.Trace.rv_airbender_soundness
example : Airbender.Trace.RVNativeBootSoundnessClaim := @Airbender.Trace.rv_native_boot_soundness
example : Airbender.JumpBranchSlt.RVTraceSoundnessClaim := @Airbender.JumpBranchSlt.rv_trace_soundness
example : Airbender.MulDiv.RVTraceSoundnessClaim := @Airbender.MulDiv.rv_trace_soundness
example : Airbender.ShiftBinop.RVTraceSoundnessClaim := @Airbender.ShiftBinop.rv_trace_soundness
example : Airbender.SubwordMemory.RVRamTraceSoundnessClaim := @Airbender.SubwordMemory.rv_ram_trace_soundness
example : Airbender.Trace.RVPooledNativeSoundnessClaim := @Airbender.Trace.rv_pooled_native_soundness
example : Airbender.Trace.BootRamZeroClaim := @Airbender.Trace.boot_ram_zero
example : Airbender.Trace.NonDeterminism.Pooled.RVNativeSoundnessClaim := @Airbender.Trace.NonDeterminism.Pooled.rv_native_soundness
example : Airbender.InitsTeardowns.StandaloneClaim := @Airbender.InitsTeardowns.standalone_properties
example : Airbender.InitsTeardowns.UnifiedClaim := @Airbender.InitsTeardowns.unified_properties
example : Airbender.Trace.NoZeroTimestampWritesClaim := @Airbender.Trace.no_zero_timestamp_writes
example : Airbender.UnifiedReduced.NoZeroTimestampWritesClaim := @Airbender.UnifiedReduced.no_zero_timestamp_writes
example : Airbender.Delegation.NoZeroTimestampWritesClaim := @Airbender.Delegation.no_zero_timestamp_writes
example : Airbender.Keccak.Split.Native.NoZeroTimestampWritesClaim := @Airbender.Keccak.Split.Native.no_zero_timestamp_writes
example : Airbender.Trace.WritesRangeCheckedClaim := @Airbender.Trace.writes_range_checked
example : Airbender.UnifiedReduced.WritesRangeCheckedClaim := @Airbender.UnifiedReduced.writes_range_checked
example : Airbender.Delegation.WritesRangeCheckedClaim := @Airbender.Delegation.writes_range_checked
example : Airbender.Keccak.Split.Native.WritesRangeCheckedClaim := @Airbender.Keccak.Split.Native.writes_range_checked
example : Airbender.InitsTeardowns.WritesRangeCheckedClaim := @Airbender.InitsTeardowns.writes_range_checked
example : Airbender.Trace.TeardownsBoundedClaim := @Airbender.Trace.teardowns_bounded
example : Airbender.UnifiedReduced.TeardownsBoundedClaim := @Airbender.UnifiedReduced.teardowns_bounded
example : Airbender.UnifiedReduced.RVExecutionSoundnessClaim := @Airbender.UnifiedReduced.rv_execution_soundness
example : Airbender.UnifiedReduced.BootRamZeroClaim := @Airbender.UnifiedReduced.boot_ram_zero
example : Airbender.Bigint.Native.RVOperationExecutionClaim := @Airbender.Bigint.Native.rv_operation_execution
example : Airbender.Blake2G.Native.RVWorkvectorSoundnessClaim := @Airbender.Blake2G.Native.rv_workvector_soundness
example : Airbender.Blake2G.Native.RVWorkvectorBoundarySoundnessClaim := @Airbender.Blake2G.Native.rv_workvector_boundary_soundness
example : Airbender.Blake2G.Native.RVWindowSoundnessClaim := @Airbender.Blake2G.Native.rv_window_soundness
example : Airbender.Blake2G.Native.RVOperationExecutionClaim := @Airbender.Blake2G.Native.rv_operation_execution
example : Airbender.Blake2Round.Native.RVOperationExecutionClaim := @Airbender.Blake2Round.Native.rv_operation_execution
example : Airbender.Blake2Round.Native.RVCompressionSoundnessClaim := @Airbender.Blake2Round.Native.rv_compression_soundness
example : Airbender.Blake2Round.Native.RVCompressionBoundarySoundnessClaim := @Airbender.Blake2Round.Native.rv_compression_boundary_soundness
example : Airbender.Blake2Round.Native.RVWindowSoundnessClaim := @Airbender.Blake2Round.Native.rv_window_soundness
example : Airbender.Keccak.Native.RVPermutationBoundarySoundnessClaim := @Airbender.Keccak.Native.rv_permutation_boundary_soundness
example : Airbender.Keccak.Native.RVPermutationSoundnessClaim := @Airbender.Keccak.Native.rv_permutation_soundness
example : Airbender.Keccak.Native.RVOperationExecutionClaim := @Airbender.Keccak.Native.rv_operation_execution
example : Airbender.Keccak.Native.RVWindowSoundnessClaim := @Airbender.Keccak.Native.rv_window_soundness
example : Airbender.Keccak.Split.Native.RVOperationExecutionClaim := @Airbender.Keccak.Split.Native.rv_operation_execution
example : Airbender.Keccak.Split.Native.RVPermutationSoundnessClaim := @Airbender.Keccak.Split.Native.rv_permutation_soundness
-- callers1: RV delegation caller claims
example : Airbender.Delegation.Caller.RVSoundnessClaim := @Airbender.Delegation.Caller.rv_soundness
example : Airbender.Delegation.Caller.RVPcSoundnessClaim := @Airbender.Delegation.Caller.rv_pc_soundness
example : Airbender.Delegation.Caller.RVRequestsSoundnessClaim := @Airbender.Delegation.Caller.rv_requests_soundness
example : Airbender.Delegation.Caller.RVRequestMemorySoundnessClaim := @Airbender.Delegation.Caller.rv_request_memory_soundness
example : Airbender.Delegation.Caller.RVOperationSoundnessClaim := @Airbender.Delegation.Caller.rv_operation_soundness
example : Airbender.Delegation.Caller.RVSharedMemorySoundnessClaim := @Airbender.Delegation.Caller.rv_shared_memory_soundness
example : Airbender.Delegation.Caller.RVSharedOperationSoundnessClaim := @Airbender.Delegation.Caller.rv_shared_operation_soundness
example : Airbender.Delegation.Caller.RVSharedSpanSoundnessClaim := @Airbender.Delegation.Caller.rv_shared_span_soundness
example : Airbender.Delegation.Caller.RVMixedMemorySoundnessClaim := @Airbender.Delegation.Caller.rv_mixed_memory_soundness
example : Airbender.Delegation.Caller.RVWorkerScheduleSoundnessClaim := @Airbender.Delegation.Caller.rv_worker_schedule_soundness
example : Airbender.Delegation.Caller.RVRequestWindowSoundnessClaim := @Airbender.Delegation.Caller.rv_request_window_soundness
example : Airbender.Delegation.Caller.RVRequestHashWindowSoundnessClaim := @Airbender.Delegation.Caller.rv_request_hash_window_soundness
example : Airbender.UnifiedReduced.Caller.RVRequestWindowSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_request_window_soundness
example : Airbender.UnifiedReduced.Caller.RVMixedMemorySoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_memory_soundness
example : Airbender.UnifiedReduced.Caller.RVSharedSpanSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_shared_span_soundness
example : Airbender.UnifiedReduced.Caller.RVRequestHashWindowSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_request_hash_window_soundness
example : Airbender.UnifiedReduced.Caller.RVMixedWindowSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_window_soundness
example : Airbender.UnifiedReduced.Caller.RVWindowProjectionSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_window_projection_soundness
example : Airbender.UnifiedReduced.Caller.RVMixedWindowSequenceSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_window_sequence_soundness
example : Airbender.UnifiedReduced.Caller.RVJointHashWindowSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_joint_hash_window_soundness
example : Airbender.UnifiedReduced.Caller.RVWindowScheduleSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_window_schedule_soundness
example : Airbender.UnifiedReduced.Caller.RVMixedWindowProjectionSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_window_projection_soundness
example : Airbender.UnifiedReduced.Caller.RVControlPreparationSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_control_preparation_soundness
example : Airbender.UnifiedReduced.Caller.RVControlPreparationWindowSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_control_preparation_window_soundness
example : Airbender.UnifiedReduced.Caller.RVProgramWindowScheduleSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_program_window_schedule_soundness
example : Airbender.UnifiedReduced.Caller.RVPreparedHashWindowSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_hash_window_soundness
example : Airbender.UnifiedReduced.Caller.RVPreparedHashSequenceSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_hash_sequence_soundness
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundRegionMasksSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_region_masks_soundness
example : Airbender.UnifiedReduced.Caller.RVPreparedProtocolSequenceSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_protocol_sequence_soundness
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundMasksSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_masks_soundness
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundWindowSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_window_soundness
example : Airbender.UnifiedReduced.Caller.RVProgramPreparedProtocolSequenceSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_program_prepared_protocol_sequence_soundness
example : Airbender.UnifiedReduced.Caller.RVCallerCyclesSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_caller_cycles_soundness
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundCyclesSoundnessClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_cycles_soundness
example : Airbender.AddSub.ArtifactImportClaim := @Airbender.AddSub.artifact_import
example : Airbender.Bigint.ArtifactImportClaim := @Airbender.Bigint.artifact_import
example : Airbender.Blake2G.ArtifactImportClaim := @Airbender.Blake2G.artifact_import
example : Airbender.Blake2Round.ArtifactImportClaim := @Airbender.Blake2Round.artifact_import
example : Airbender.InitsTeardowns.StandaloneImportClaim := @Airbender.InitsTeardowns.standalone_import
example : Airbender.InitsTeardowns.StandaloneBytesClaim := @Airbender.InitsTeardowns.standalone_bytes
example : Airbender.InitsTeardowns.UnifiedImportClaim := @Airbender.InitsTeardowns.unified_import
example : Airbender.JumpBranchSlt.ArtifactImportClaim := @Airbender.JumpBranchSlt.artifact_import
example : Airbender.Keccak.ArtifactImportClaim := @Airbender.Keccak.artifact_import
example : Airbender.Keccak.Split.Chi5.ArtifactImportClaim := @Airbender.Keccak.Split.Chi5.artifact_import
example : Airbender.Keccak.Split.ColumnParity.ArtifactImportClaim := @Airbender.Keccak.Split.ColumnParity.artifact_import
example : Airbender.Keccak.Split.ThetaRho.ArtifactImportClaim := @Airbender.Keccak.Split.ThetaRho.artifact_import
example : Airbender.MulDiv.ArtifactImportClaim := @Airbender.MulDiv.artifact_import
example : Airbender.ShiftBinop.ArtifactImportClaim := @Airbender.ShiftBinop.artifact_import
example : Airbender.SubwordMemory.ArtifactImportClaim := @Airbender.SubwordMemory.artifact_import
example : Airbender.UnifiedReduced.ArtifactImportClaim := @Airbender.UnifiedReduced.artifact_import
example : Airbender.WordMemory.ArtifactImportClaim := @Airbender.WordMemory.artifact_import
example : Airbender.PlacementsClaim := @Airbender.placements_claim
example : Airbender.Json.ParseSoundClaim := @Airbender.Json.parse_sound
example : Airbender.Json.TextUniqueClaim := @Airbender.Json.text_unique
example : Airbender.DecodeClaim := @Airbender.decode_claim
example : Airbender.ConstantsClaim := @Airbender.constants_claim

#print axioms Airbender.AddSub.rv_soundness
#print axioms Airbender.Bigint.Memory.rv_addresses_soundness
#print axioms Airbender.Blake2G.soundness
#print axioms Airbender.JumpBranchSlt.Comparison.rv_soundness
#print axioms Airbender.JumpBranchSlt.Branch.rv_soundness
#print axioms Airbender.JumpBranchSlt.Jump.rv_soundness
#print axioms Airbender.MulDiv.rv_soundness
#print axioms Airbender.ShiftBinop.rv_soundness
#print axioms Airbender.SubwordMemory.rv_soundness
#print axioms Airbender.WordMemory.rv_soundness
#print axioms Airbender.PCState.outgoing_bounds
#print axioms Airbender.decode_is_sail
#print axioms Airbender.step_is_airbender
#print axioms Airbender.machine_checks_claim
#print axioms RV.calls_run
#print axioms RV.blake_compress_run
#print axioms RV.blake_hash_run
#print axioms RV.blake_compress_run10
#print axioms RV.blake_hash_run10
#print axioms RV.blake_g_run
#print axioms RV.blake_g_run10
#print axioms RV.keccak_special5_run
#print axioms RV.keccak_f1600_run
#print axioms RV.standard_vectors
#print axioms Airbender.Delegation.rv_native_memory_execution
#print axioms Airbender.Delegation.rv_operation_memory_soundness
#print axioms Airbender.Delegation.rv_memory_soundness
#print axioms Airbender.Trace.rv_airbender_soundness
#print axioms Airbender.Trace.rv_native_boot_soundness
#print axioms Airbender.JumpBranchSlt.rv_trace_soundness
#print axioms Airbender.MulDiv.rv_trace_soundness
#print axioms Airbender.ShiftBinop.rv_trace_soundness
#print axioms Airbender.SubwordMemory.rv_ram_trace_soundness
#print axioms Airbender.Trace.rv_pooled_native_soundness
#print axioms Airbender.Trace.boot_ram_zero
#print axioms Airbender.Trace.NonDeterminism.Pooled.rv_native_soundness
#print axioms Airbender.InitsTeardowns.standalone_claim
#print axioms Airbender.InitsTeardowns.unified_claim
#print axioms Airbender.Trace.no_zero_timestamp_writes
#print axioms Airbender.UnifiedReduced.no_zero_timestamp_writes
#print axioms Airbender.Delegation.no_zero_timestamp_writes
#print axioms Airbender.Keccak.Split.Native.no_zero_timestamp_writes
#print axioms Airbender.Trace.writes_range_checked
#print axioms Airbender.UnifiedReduced.writes_range_checked
#print axioms Airbender.Delegation.writes_range_checked
#print axioms Airbender.Keccak.Split.Native.writes_range_checked
#print axioms Airbender.InitsTeardowns.writes_range_checked
#print axioms Airbender.Trace.teardowns_bounded
#print axioms Airbender.UnifiedReduced.teardowns_bounded
#print axioms Airbender.UnifiedReduced.rv_execution_soundness
#print axioms Airbender.UnifiedReduced.boot_ram_zero
#print axioms Airbender.Bigint.Native.rv_operation_execution
#print axioms Airbender.Blake2G.Native.rv_workvector_soundness
#print axioms Airbender.Blake2G.Native.rv_workvector_boundary_soundness
#print axioms Airbender.Blake2G.Native.rv_window_soundness
#print axioms Airbender.Blake2G.Native.rv_operation_execution
#print axioms Airbender.Blake2Round.Native.rv_operation_execution
#print axioms Airbender.Blake2Round.Native.rv_compression_soundness
#print axioms Airbender.Blake2Round.Native.rv_compression_boundary_soundness
#print axioms Airbender.Blake2Round.Native.rv_window_soundness
#print axioms Airbender.Keccak.Native.rv_permutation_boundary_soundness
#print axioms Airbender.Keccak.Native.rv_permutation_soundness
#print axioms Airbender.Keccak.Native.rv_operation_execution
#print axioms Airbender.Keccak.Native.rv_window_soundness
#print axioms Airbender.Keccak.Split.Native.rv_operation_execution
#print axioms Airbender.Keccak.Split.Native.rv_permutation_soundness
-- callers1: RV delegation caller claims
#print axioms Airbender.Delegation.Caller.rv_soundness
#print axioms Airbender.Delegation.Caller.rv_pc_soundness
#print axioms Airbender.Delegation.Caller.rv_requests_soundness
#print axioms Airbender.Delegation.Caller.rv_request_memory_soundness
#print axioms Airbender.Delegation.Caller.rv_operation_soundness
#print axioms Airbender.Delegation.Caller.rv_shared_memory_soundness
#print axioms Airbender.Delegation.Caller.rv_shared_operation_soundness
#print axioms Airbender.Delegation.Caller.rv_shared_span_soundness
#print axioms Airbender.Delegation.Caller.rv_mixed_memory_soundness
#print axioms Airbender.Delegation.Caller.rv_worker_schedule_soundness
#print axioms Airbender.Delegation.Caller.rv_request_window_soundness
#print axioms Airbender.Delegation.Caller.rv_request_hash_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_request_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_memory_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_shared_span_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_request_hash_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_window_projection_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_sequence_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_joint_hash_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_window_schedule_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_projection_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_control_preparation_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_control_preparation_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_program_window_schedule_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_hash_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_hash_sequence_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_region_masks_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_protocol_sequence_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_masks_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_window_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_program_prepared_protocol_sequence_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_caller_cycles_soundness
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_cycles_soundness
#print axioms Airbender.AddSub.artifact_import
#print axioms Airbender.Bigint.artifact_import
#print axioms Airbender.Blake2G.artifact_import
#print axioms Airbender.Blake2Round.artifact_import
#print axioms Airbender.InitsTeardowns.standalone_import
#print axioms Airbender.InitsTeardowns.standalone_bytes
#print axioms Airbender.InitsTeardowns.unified_import
#print axioms Airbender.JumpBranchSlt.artifact_import
#print axioms Airbender.Keccak.artifact_import
#print axioms Airbender.Keccak.Split.Chi5.artifact_import
#print axioms Airbender.Keccak.Split.ColumnParity.artifact_import
#print axioms Airbender.Keccak.Split.ThetaRho.artifact_import
#print axioms Airbender.MulDiv.artifact_import
#print axioms Airbender.ShiftBinop.artifact_import
#print axioms Airbender.SubwordMemory.artifact_import
#print axioms Airbender.UnifiedReduced.artifact_import
#print axioms Airbender.WordMemory.artifact_import
#print axioms Airbender.placements_claim
#print axioms Airbender.Json.parse_sound
#print axioms Airbender.Json.text_unique
#print axioms Airbender.decode_claim
#print axioms Airbender.constants_claim
-- P4.2 non-vacuity (statements)
example : Airbender.Delegation.RVNativeMemoryExecutionSatisfiableClaim := @Airbender.Delegation.rv_native_memory_execution_satisfiable
#print axioms Airbender.Delegation.rv_native_memory_execution_satisfiable
example : Airbender.Delegation.RVOperationMemorySoundnessSatisfiableClaim := @Airbender.Delegation.rv_operation_memory_soundness_satisfiable
#print axioms Airbender.Delegation.rv_operation_memory_soundness_satisfiable
example : Airbender.Delegation.RVMemorySoundnessSatisfiableClaim := @Airbender.Delegation.rv_memory_soundness_satisfiable
#print axioms Airbender.Delegation.rv_memory_soundness_satisfiable
example : Airbender.Delegation.NoZeroTimestampWritesSatisfiableClaim := @Airbender.Delegation.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.Delegation.no_zero_timestamp_writes_satisfiable
example : Airbender.Keccak.Split.Native.NoZeroTimestampWritesSatisfiableClaim := @Airbender.Keccak.Split.Native.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.Keccak.Split.Native.no_zero_timestamp_writes_satisfiable
example : Airbender.Delegation.WritesRangeCheckedSatisfiableClaim := @Airbender.Delegation.writes_range_checked_satisfiable
#print axioms Airbender.Delegation.writes_range_checked_satisfiable
example : Airbender.InitsTeardowns.WritesRangeCheckedSatisfiableClaim := @Airbender.InitsTeardowns.writes_range_checked_satisfiable
#print axioms Airbender.InitsTeardowns.writes_range_checked_satisfiable
example : Airbender.Bigint.Native.RVOperationExecutionSatisfiableClaim := @Airbender.Bigint.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Bigint.Native.rv_operation_execution_satisfiable
example : Airbender.Trace.RVPooledNativeSoundnessSatisfiableClaim := @Airbender.Trace.rv_pooled_native_soundness_satisfiable
#print axioms Airbender.Trace.rv_pooled_native_soundness_satisfiable
example : Airbender.Trace.BootRamZeroSatisfiableClaim := @Airbender.Trace.boot_ram_zero_satisfiable
#print axioms Airbender.Trace.boot_ram_zero_satisfiable
example : Airbender.Trace.NonDeterminism.Pooled.RVNativeSoundnessSatisfiableClaim := @Airbender.Trace.NonDeterminism.Pooled.rv_native_soundness_satisfiable
#print axioms Airbender.Trace.NonDeterminism.Pooled.rv_native_soundness_satisfiable
example : Airbender.Trace.NoZeroTimestampWritesSatisfiableClaim := @Airbender.Trace.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.Trace.no_zero_timestamp_writes_satisfiable
example : Airbender.Trace.WritesRangeCheckedSatisfiableClaim := @Airbender.Trace.writes_range_checked_satisfiable
#print axioms Airbender.Trace.writes_range_checked_satisfiable
example : Airbender.Trace.TeardownsBoundedSatisfiableClaim := @Airbender.Trace.teardowns_bounded_satisfiable
#print axioms Airbender.Trace.teardowns_bounded_satisfiable
example : Airbender.Trace.RVAirbenderSoundnessSatisfiableClaim := @Airbender.Trace.rv_airbender_soundness_satisfiable
#print axioms Airbender.Trace.rv_airbender_soundness_satisfiable
example : Airbender.Trace.RVNativeBootSoundnessSatisfiableClaim := @Airbender.Trace.rv_native_boot_soundness_satisfiable
#print axioms Airbender.Trace.rv_native_boot_soundness_satisfiable
example : Airbender.UnifiedReduced.RVExecutionSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.rv_execution_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.rv_execution_soundness_satisfiable
example : Airbender.UnifiedReduced.BootRamZeroSatisfiableClaim := @Airbender.UnifiedReduced.boot_ram_zero_satisfiable
#print axioms Airbender.UnifiedReduced.boot_ram_zero_satisfiable
example : Airbender.UnifiedReduced.NoZeroTimestampWritesSatisfiableClaim := @Airbender.UnifiedReduced.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.UnifiedReduced.no_zero_timestamp_writes_satisfiable
example : Airbender.UnifiedReduced.WritesRangeCheckedSatisfiableClaim := @Airbender.UnifiedReduced.writes_range_checked_satisfiable
#print axioms Airbender.UnifiedReduced.writes_range_checked_satisfiable
example : Airbender.UnifiedReduced.TeardownsBoundedSatisfiableClaim := @Airbender.UnifiedReduced.teardowns_bounded_satisfiable
#print axioms Airbender.UnifiedReduced.teardowns_bounded_satisfiable
example : Airbender.Blake2G.Native.RVOperationExecutionSatisfiableClaim := @Airbender.Blake2G.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Blake2G.Native.rv_operation_execution_satisfiable
example : Airbender.Keccak.Native.RVOperationExecutionSatisfiableClaim := @Airbender.Keccak.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Keccak.Native.rv_operation_execution_satisfiable
example : Airbender.Keccak.Split.Native.RVOperationExecutionSatisfiableClaim := @Airbender.Keccak.Split.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Keccak.Split.Native.rv_operation_execution_satisfiable
example : Airbender.Keccak.Split.Native.WritesRangeCheckedSatisfiableClaim := @Airbender.Keccak.Split.Native.writes_range_checked_satisfiable
#print axioms Airbender.Keccak.Split.Native.writes_range_checked_satisfiable
example : Airbender.Blake2Round.Native.RVOperationExecutionSatisfiableClaim := @Airbender.Blake2Round.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_operation_execution_satisfiable
example : Airbender.UnifiedReduced.Caller.RVMixedMemorySoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_memory_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_memory_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVRequestWindowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_request_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_request_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVMixedWindowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVWindowProjectionSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_window_projection_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_window_projection_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVWindowScheduleSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_window_schedule_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_window_schedule_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVMixedWindowProjectionSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_window_projection_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_projection_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVMixedWindowSequenceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_mixed_window_sequence_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_sequence_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVCallerCyclesSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_caller_cycles_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_caller_cycles_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVControlPreparationSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_control_preparation_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_control_preparation_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVControlPreparationWindowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_control_preparation_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_control_preparation_window_soundness_satisfiable

example : Airbender.JumpBranchSlt.RVTraceSoundnessSatisfiableClaim := @Airbender.JumpBranchSlt.rv_trace_soundness_satisfiable
#print axioms Airbender.JumpBranchSlt.rv_trace_soundness_satisfiable
example : Airbender.MulDiv.RVTraceSoundnessSatisfiableClaim := @Airbender.MulDiv.rv_trace_soundness_satisfiable
#print axioms Airbender.MulDiv.rv_trace_soundness_satisfiable
example : Airbender.ShiftBinop.RVTraceSoundnessSatisfiableClaim := @Airbender.ShiftBinop.rv_trace_soundness_satisfiable
#print axioms Airbender.ShiftBinop.rv_trace_soundness_satisfiable
example : Airbender.SubwordMemory.RVRamTraceSoundnessSatisfiableClaim := @Airbender.SubwordMemory.rv_ram_trace_soundness_satisfiable
#print axioms Airbender.SubwordMemory.rv_ram_trace_soundness_satisfiable

example : Airbender.Delegation.Caller.RVSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_soundness_satisfiable
example : Airbender.Delegation.Caller.RVPcSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_pc_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_pc_soundness_satisfiable
example : Airbender.Delegation.Caller.RVRequestsSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_requests_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_requests_soundness_satisfiable
example : Airbender.Delegation.Caller.RVRequestMemorySoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_request_memory_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_request_memory_soundness_satisfiable
example : Airbender.Delegation.Caller.RVOperationSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_operation_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_operation_soundness_satisfiable
example : Airbender.Delegation.Caller.RVSharedMemorySoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_shared_memory_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_shared_memory_soundness_satisfiable
example : Airbender.Delegation.Caller.RVSharedOperationSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_shared_operation_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_shared_operation_soundness_satisfiable
example : Airbender.Delegation.Caller.RVMixedMemorySoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_mixed_memory_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_mixed_memory_soundness_satisfiable
example : Airbender.Delegation.Caller.RVWorkerScheduleSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_worker_schedule_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_worker_schedule_soundness_satisfiable
example : Airbender.Delegation.Caller.RVRequestWindowSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_request_window_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_request_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVProgramWindowScheduleSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_program_window_schedule_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_program_window_schedule_soundness_satisfiable
example : Airbender.Blake2G.Native.RVWorkvectorSoundnessSatisfiableClaim := @Airbender.Blake2G.Native.rv_workvector_soundness_satisfiable
#print axioms Airbender.Blake2G.Native.rv_workvector_soundness_satisfiable
example : Airbender.Blake2G.Native.RVWorkvectorBoundarySoundnessSatisfiableClaim := @Airbender.Blake2G.Native.rv_workvector_boundary_soundness_satisfiable
#print axioms Airbender.Blake2G.Native.rv_workvector_boundary_soundness_satisfiable
example : Airbender.Blake2G.Native.RVWindowSoundnessSatisfiableClaim := @Airbender.Blake2G.Native.rv_window_soundness_satisfiable
#print axioms Airbender.Blake2G.Native.rv_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVSharedSpanSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_shared_span_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_shared_span_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVRequestHashWindowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_request_hash_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_request_hash_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVJointHashWindowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_joint_hash_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_joint_hash_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVPreparedHashWindowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_hash_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_hash_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVPreparedHashSequenceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_hash_sequence_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_hash_sequence_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVPreparedProtocolSequenceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_protocol_sequence_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_protocol_sequence_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVProgramPreparedProtocolSequenceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_program_prepared_protocol_sequence_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_program_prepared_protocol_sequence_soundness_satisfiable
example : Airbender.Delegation.Caller.RVSharedSpanSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_shared_span_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_shared_span_soundness_satisfiable
example : Airbender.Delegation.Caller.RVRequestHashWindowSoundnessSatisfiableClaim := @Airbender.Delegation.Caller.rv_request_hash_window_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_request_hash_window_soundness_satisfiable

example : Airbender.Keccak.Split.Native.RVPermutationSoundnessSatisfiableClaim := @Airbender.Keccak.Split.Native.rv_permutation_soundness_satisfiable
#print axioms Airbender.Keccak.Split.Native.rv_permutation_soundness_satisfiable

example : Airbender.Keccak.Native.RVPermutationSoundnessSatisfiableClaim := @Airbender.Keccak.Native.rv_permutation_soundness_satisfiable
#print axioms Airbender.Keccak.Native.rv_permutation_soundness_satisfiable
example : Airbender.Keccak.Native.RVPermutationBoundarySoundnessSatisfiableClaim := @Airbender.Keccak.Native.rv_permutation_boundary_soundness_satisfiable
#print axioms Airbender.Keccak.Native.rv_permutation_boundary_soundness_satisfiable
example : Airbender.Keccak.Native.RVWindowSoundnessSatisfiableClaim := @Airbender.Keccak.Native.rv_window_soundness_satisfiable
#print axioms Airbender.Keccak.Native.rv_window_soundness_satisfiable

example : Airbender.Blake2Round.Native.RVCompressionSoundnessSatisfiableClaim := @Airbender.Blake2Round.Native.rv_compression_soundness_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_compression_soundness_satisfiable
example : Airbender.Blake2Round.Native.RVCompressionBoundarySoundnessSatisfiableClaim := @Airbender.Blake2Round.Native.rv_compression_boundary_soundness_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_compression_boundary_soundness_satisfiable
example : Airbender.Blake2Round.Native.RVWindowSoundnessSatisfiableClaim := @Airbender.Blake2Round.Native.rv_window_soundness_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundRegionMasksSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_region_masks_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_region_masks_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundMasksSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_masks_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_masks_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundWindowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_window_soundness_satisfiable
example : Airbender.UnifiedReduced.Caller.RVPreparedRoundCyclesSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Caller.rv_prepared_round_cycles_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_cycles_soundness_satisfiable

-- Each row soundness claim has a separate proved witness condition.
example : Airbender.AddSub.RVSatisfiableClaim := @Airbender.AddSub.rv_satisfiable
#print axioms Airbender.AddSub.rv_satisfiable
example : Airbender.MulDiv.RVSatisfiableClaim := @Airbender.MulDiv.rv_satisfiable
#print axioms Airbender.MulDiv.rv_satisfiable
example : Airbender.ShiftBinop.RVSatisfiableClaim := @Airbender.ShiftBinop.rv_satisfiable
#print axioms Airbender.ShiftBinop.rv_satisfiable
example : Airbender.SubwordMemory.RVSatisfiableClaim := @Airbender.SubwordMemory.rv_satisfiable
#print axioms Airbender.SubwordMemory.rv_satisfiable
example : Airbender.WordMemory.RVSatisfiableClaim := @Airbender.WordMemory.rv_satisfiable
#print axioms Airbender.WordMemory.rv_satisfiable
example : Airbender.JumpBranchSlt.Comparison.RVSatisfiableClaim := @Airbender.JumpBranchSlt.Comparison.rv_satisfiable
#print axioms Airbender.JumpBranchSlt.Comparison.rv_satisfiable
example : Airbender.JumpBranchSlt.Branch.RVSatisfiableClaim := @Airbender.JumpBranchSlt.Branch.rv_satisfiable
#print axioms Airbender.JumpBranchSlt.Branch.rv_satisfiable
example : Airbender.JumpBranchSlt.Jump.RVSatisfiableClaim := @Airbender.JumpBranchSlt.Jump.rv_satisfiable
#print axioms Airbender.JumpBranchSlt.Jump.rv_satisfiable

-- Trace statement equivalence checks.
example : Airbender.Trace.RVAirbenderSoundnessClaim ↔ Airbender.Trace.Restatement.OldRVAirbenderSoundnessClaim := Airbender.Trace.Restatement.RVAirbenderSoundnessClaim_restatement
#print axioms Airbender.Trace.Restatement.RVAirbenderSoundnessClaim_restatement
example : Airbender.Trace.RVAirbenderSoundnessSatisfiableClaim ↔ Airbender.Trace.Restatement.OldRVAirbenderSoundnessSatisfiableClaim := Airbender.Trace.Restatement.RVAirbenderSoundnessSatisfiableClaim_restatement
#print axioms Airbender.Trace.Restatement.RVAirbenderSoundnessSatisfiableClaim_restatement
example : Airbender.JumpBranchSlt.RVTraceSoundnessClaim ↔ Airbender.JumpBranchSlt.Restatement.OldRVTraceSoundnessClaim := Airbender.JumpBranchSlt.Restatement.RVTraceSoundnessClaim_restatement
#print axioms Airbender.JumpBranchSlt.Restatement.RVTraceSoundnessClaim_restatement
example : Airbender.JumpBranchSlt.RVTraceSoundnessSatisfiableClaim ↔ Airbender.JumpBranchSlt.Restatement.OldRVTraceSoundnessSatisfiableClaim := Airbender.JumpBranchSlt.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
#print axioms Airbender.JumpBranchSlt.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
example : Airbender.MulDiv.RVTraceSoundnessClaim ↔ Airbender.MulDiv.Restatement.OldRVTraceSoundnessClaim := Airbender.MulDiv.Restatement.RVTraceSoundnessClaim_restatement
#print axioms Airbender.MulDiv.Restatement.RVTraceSoundnessClaim_restatement
example : Airbender.MulDiv.RVTraceSoundnessSatisfiableClaim ↔ Airbender.MulDiv.Restatement.OldRVTraceSoundnessSatisfiableClaim := Airbender.MulDiv.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
#print axioms Airbender.MulDiv.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
example : Airbender.ShiftBinop.RVTraceSoundnessClaim ↔ Airbender.ShiftBinop.Restatement.OldRVTraceSoundnessClaim := Airbender.ShiftBinop.Restatement.RVTraceSoundnessClaim_restatement
#print axioms Airbender.ShiftBinop.Restatement.RVTraceSoundnessClaim_restatement
example : Airbender.ShiftBinop.RVTraceSoundnessSatisfiableClaim ↔ Airbender.ShiftBinop.Restatement.OldRVTraceSoundnessSatisfiableClaim := Airbender.ShiftBinop.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
#print axioms Airbender.ShiftBinop.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
example : Airbender.SubwordMemory.RVRamTraceSoundnessClaim ↔ Airbender.SubwordMemory.Restatement.OldRVRamTraceSoundnessClaim := Airbender.SubwordMemory.Restatement.RVRamTraceSoundnessClaim_restatement
#print axioms Airbender.SubwordMemory.Restatement.RVRamTraceSoundnessClaim_restatement
example : Airbender.SubwordMemory.RVRamTraceSoundnessSatisfiableClaim ↔ Airbender.SubwordMemory.Restatement.OldRVRamTraceSoundnessSatisfiableClaim := Airbender.SubwordMemory.Restatement.RVRamTraceSoundnessSatisfiableClaim_restatement
#print axioms Airbender.SubwordMemory.Restatement.RVRamTraceSoundnessSatisfiableClaim_restatement

example : Airbender.InitsTeardowns.StandaloneSatisfiableClaim := Airbender.InitsTeardowns.standalone_satisfiable

example : Airbender.InitsTeardowns.UnifiedSatisfiableClaim := Airbender.InitsTeardowns.unified_satisfiable

-- Explicit property contracts and their witness conditions.
#print axioms Airbender.InitsTeardowns.standalone_properties
#print axioms Airbender.InitsTeardowns.standalone_satisfiable
#print axioms Airbender.InitsTeardowns.unified_properties
#print axioms Airbender.InitsTeardowns.unified_satisfiable
#print axioms Airbender.Bigint.Memory.Restatement.property_restatement
#print axioms Airbender.Blake2G.Restatement.property_restatement

example : Airbender.VerifierBoundary.TerminalStateSoundnessClaim := @Airbender.VerifierBoundary.terminal_state_soundness
#print axioms Airbender.VerifierBoundary.terminal_state_soundness

example : Airbender.VerifierBoundary.TerminalBoundSoundnessClaim := @Airbender.VerifierBoundary.terminal_bound_soundness
#print axioms Airbender.VerifierBoundary.terminal_bound_soundness

example : Airbender.VerifierBoundary.TerminalStateSatisfiableClaim := @Airbender.VerifierBoundary.terminal_state_satisfiable
#print axioms Airbender.VerifierBoundary.terminal_state_satisfiable

example : Airbender.VerifierBoundary.TerminalBoundSatisfiableClaim := @Airbender.VerifierBoundary.terminal_bound_satisfiable
#print axioms Airbender.VerifierBoundary.terminal_bound_satisfiable

example : Airbender.Compiler.AddSubCachedDescriptionClaim := Airbender.Compiler.addSub_cached_description

#print axioms Airbender.Compiler.addSub_cached_description

example : Airbender.Compiler.BigintCachedDescriptionClaim := Airbender.Compiler.bigint_cached_description

#print axioms Airbender.Compiler.bigint_cached_description

example : Airbender.Compiler.BlakeGCachedDescriptionClaim := Airbender.Compiler.blakeG_cached_description

#print axioms Airbender.Compiler.blakeG_cached_description

example : Airbender.Compiler.BlakeRoundCachedDescriptionClaim := Airbender.Compiler.blakeRound_cached_description

#print axioms Airbender.Compiler.blakeRound_cached_description

example : Airbender.Compiler.JumpBranchCachedDescriptionClaim := Airbender.Compiler.jumpBranch_cached_description

#print axioms Airbender.Compiler.jumpBranch_cached_description

example : Airbender.Compiler.KeccakCachedDescriptionClaim := Airbender.Compiler.keccak_cached_description

#print axioms Airbender.Compiler.keccak_cached_description

example : Airbender.Compiler.MulDivCachedDescriptionClaim := Airbender.Compiler.mulDiv_cached_description

#print axioms Airbender.Compiler.mulDiv_cached_description

example : Airbender.Compiler.ShiftBinopCachedDescriptionClaim := Airbender.Compiler.shiftBinop_cached_description

#print axioms Airbender.Compiler.shiftBinop_cached_description

example : Airbender.Compiler.SubwordMemoryCachedDescriptionClaim := Airbender.Compiler.subwordMemory_cached_description

#print axioms Airbender.Compiler.subwordMemory_cached_description

example : Airbender.Compiler.UnifiedCachedDescriptionClaim := Airbender.Compiler.unified_cached_description

#print axioms Airbender.Compiler.unified_cached_description

example : Airbender.Compiler.WordMemoryCachedDescriptionClaim := Airbender.Compiler.wordMemory_cached_description

#print axioms Airbender.Compiler.wordMemory_cached_description

example : Airbender.InitsTeardowns.Native.StandaloneBindingClaim := Airbender.InitsTeardowns.Native.standalone_binding

#print axioms Airbender.InitsTeardowns.Native.standalone_binding

example : Airbender.InitsTeardowns.Native.StandaloneSoundnessClaim := Airbender.InitsTeardowns.Native.standalone_soundness

#print axioms Airbender.InitsTeardowns.Native.standalone_soundness

example : Airbender.InitsTeardowns.Native.StandaloneSatisfiableClaim := Airbender.InitsTeardowns.Native.standalone_satisfiable

#print axioms Airbender.InitsTeardowns.Native.standalone_satisfiable

example : Airbender.InitsTeardowns.Native.UnifiedBindingClaim := Airbender.InitsTeardowns.Native.unified_binding

#print axioms Airbender.InitsTeardowns.Native.unified_binding

example : Airbender.InitsTeardowns.Native.UnifiedSoundnessClaim := Airbender.InitsTeardowns.Native.unified_soundness

#print axioms Airbender.InitsTeardowns.Native.unified_soundness

example : Airbender.InitsTeardowns.Native.UnifiedSatisfiableClaim := Airbender.InitsTeardowns.Native.unified_satisfiable

#print axioms Airbender.InitsTeardowns.Native.unified_satisfiable

example : Airbender.Blake2Round.Mask.SoundnessClaim := Airbender.Blake2Round.Mask.soundness

#print axioms Airbender.Blake2Round.Mask.soundness

example : Airbender.Blake2Round.Mask.SatisfiableClaim := Airbender.Blake2Round.Mask.satisfiable

#print axioms Airbender.Blake2Round.Mask.satisfiable

example : Airbender.Trace.Machine.UnrolledFullUnsigned := Airbender.Trace.Machine.unrolled_full_unsigned

#print axioms Airbender.Trace.Machine.unrolled_full_unsigned

example : Airbender.Trace.Machine.UnrolledReduced := Airbender.Trace.Machine.unrolled_reduced

#print axioms Airbender.Trace.Machine.unrolled_reduced

example : Airbender.Trace.Machine.Unified := Airbender.Trace.Machine.unified

#print axioms Airbender.Trace.Machine.unified

example : Airbender.Trace.Machine.PaddedUnrolledFullUnsigned := Airbender.Trace.Machine.padded_unrolled_full_unsigned

#print axioms Airbender.Trace.Machine.padded_unrolled_full_unsigned

example : Airbender.Trace.Machine.PaddedUnrolledReduced := Airbender.Trace.Machine.padded_unrolled_reduced

#print axioms Airbender.Trace.Machine.padded_unrolled_reduced

example : Airbender.Trace.Machine.PaddedUnified := Airbender.Trace.Machine.padded_unified

#print axioms Airbender.Trace.Machine.padded_unified

example : Airbender.PaddingBoundary.ContributionSoundnessClaim := Airbender.PaddingBoundary.contribution_soundness

#print axioms Airbender.PaddingBoundary.contribution_soundness

example : Airbender.PaddingBoundary.ProductSoundnessClaim := Airbender.PaddingBoundary.product_soundness

#print axioms Airbender.PaddingBoundary.product_soundness

example : Airbender.PaddingBoundary.ProjectionClaim := Airbender.PaddingBoundary.projection

#print axioms Airbender.PaddingBoundary.projection

example : RV.ValidUse.BigintReferenceClaim := RV.ValidUse.bigint_reference

#print axioms RV.ValidUse.bigint_reference

example : RV.ValidUse.GReferenceClaim := RV.ValidUse.g_reference

#print axioms RV.ValidUse.g_reference

example : RV.ValidUse.RoundReferenceClaim := RV.ValidUse.round_reference

#print axioms RV.ValidUse.round_reference

example : RV.ValidUse.HashReferenceClaim := RV.ValidUse.hash_reference

#print axioms RV.ValidUse.hash_reference

example : RV.ValidUse.SplitKeccakReferenceClaim := RV.ValidUse.split_keccak_reference

#print axioms RV.ValidUse.split_keccak_reference

example : RV.ValidUse.Special5ReferenceClaim := RV.ValidUse.special5_reference

#print axioms RV.ValidUse.special5_reference

example : Airbender.Trace.Machine.UnrolledHashSegmentationClaim := Airbender.Trace.Machine.unrolled_hash_segmentation

#print axioms Airbender.Trace.Machine.unrolled_hash_segmentation

example : Airbender.Trace.Machine.UnifiedHashSegmentationClaim := Airbender.Trace.Machine.unified_hash_segmentation

#print axioms Airbender.Trace.Machine.unified_hash_segmentation

example : Airbender.Trace.Machine.UnrolledCodeHashSegmentationClaim := Airbender.Trace.Machine.unrolled_code_hash_segmentation

#print axioms Airbender.Trace.Machine.unrolled_code_hash_segmentation

example : Airbender.Trace.Machine.UnifiedCodeHashSegmentationClaim := Airbender.Trace.Machine.unified_code_hash_segmentation

#print axioms Airbender.Trace.Machine.unified_code_hash_segmentation

example : Airbender.Compiler.AddSubCachedArithmeticClaim := Airbender.Compiler.addSub_cached_arithmetic

#print axioms Airbender.Compiler.addSub_cached_arithmetic

example : Airbender.Compiler.BigintCachedArithmeticClaim := Airbender.Compiler.bigint_cached_arithmetic

#print axioms Airbender.Compiler.bigint_cached_arithmetic

example : Airbender.Compiler.BlakeGCachedArithmeticClaim := Airbender.Compiler.blakeG_cached_arithmetic

#print axioms Airbender.Compiler.blakeG_cached_arithmetic

example : Airbender.Compiler.BlakeRoundCachedArithmeticClaim := Airbender.Compiler.blakeRound_cached_arithmetic

#print axioms Airbender.Compiler.blakeRound_cached_arithmetic

example : Airbender.Compiler.JumpBranchCachedArithmeticClaim := Airbender.Compiler.jumpBranch_cached_arithmetic

#print axioms Airbender.Compiler.jumpBranch_cached_arithmetic

example : Airbender.Compiler.KeccakCachedArithmeticClaim := Airbender.Compiler.keccak_cached_arithmetic

#print axioms Airbender.Compiler.keccak_cached_arithmetic

example : Airbender.Compiler.MulDivCachedArithmeticClaim := Airbender.Compiler.mulDiv_cached_arithmetic

#print axioms Airbender.Compiler.mulDiv_cached_arithmetic

example : Airbender.Compiler.ShiftBinopCachedArithmeticClaim := Airbender.Compiler.shiftBinop_cached_arithmetic

#print axioms Airbender.Compiler.shiftBinop_cached_arithmetic

example : Airbender.Compiler.SubwordMemoryCachedArithmeticClaim := Airbender.Compiler.subwordMemory_cached_arithmetic

#print axioms Airbender.Compiler.subwordMemory_cached_arithmetic

example : Airbender.Compiler.UnifiedCachedArithmeticClaim := Airbender.Compiler.unified_cached_arithmetic

#print axioms Airbender.Compiler.unified_cached_arithmetic

example : Airbender.Compiler.WordMemoryCachedArithmeticClaim := Airbender.Compiler.wordMemory_cached_arithmetic

#print axioms Airbender.Compiler.wordMemory_cached_arithmetic

example : Airbender.Compiler.NativeLookups.CachedLookupSelectorsClaim := Airbender.Compiler.NativeLookups.cached_lookup_selectors

example : Airbender.Compiler.NativeLookups.CachedLookupSelectorsSatisfiableClaim := Airbender.Compiler.NativeLookups.cached_lookup_selectors_satisfiable

#print axioms Airbender.Compiler.NativeLookups.cached_lookup_selectors
#print axioms Airbender.Compiler.NativeLookups.cached_lookup_selectors_satisfiable

example : Airbender.Trace.Machine.Native.UnrolledFullFromNative := Airbender.Trace.Machine.Native.unrolled_full_from_native

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native

example : Airbender.Trace.Machine.Native.UnrolledReducedFromNative := Airbender.Trace.Machine.Native.unrolled_reduced_from_native

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native

example : Airbender.Trace.Machine.Native.UnifiedFromNative := Airbender.Trace.Machine.Native.unified_from_native

#print axioms Airbender.Trace.Machine.Native.unified_from_native

example : Airbender.DecodeIsSailSatisfiableClaim := Airbender.decode_is_sail_satisfiable

#print axioms Airbender.decode_is_sail_satisfiable

example : Airbender.StepIsAirbenderSatisfiableClaim := Airbender.step_is_airbender_satisfiable

#print axioms Airbender.step_is_airbender_satisfiable

example : Airbender.RunIsAirbenderClaim := Airbender.run_is_airbender

#print axioms Airbender.run_is_airbender

example : Airbender.AgreeExistsClaim := Airbender.agree_exists

#print axioms Airbender.agree_exists

example : Airbender.FetchKeepsConfiguredClaim := Airbender.fetch_keeps_configured

#print axioms Airbender.fetch_keeps_configured

example : Airbender.RunIsAirbenderSatisfiableClaim := Airbender.run_is_airbender_satisfiable

#print axioms Airbender.run_is_airbender_satisfiable

example : Airbender.AgreeExistsSatisfiableClaim := Airbender.agree_exists_satisfiable

#print axioms Airbender.agree_exists_satisfiable

example : Airbender.FetchKeepsConfiguredSatisfiableClaim := Airbender.fetch_keeps_configured_satisfiable

#print axioms Airbender.fetch_keeps_configured_satisfiable

example : Airbender.Trace.Machine.UnrolledFullUnsignedSailClaim := Airbender.Trace.Machine.unrolled_full_unsigned_sail

#print axioms Airbender.Trace.Machine.unrolled_full_unsigned_sail

example : Airbender.Trace.Machine.UnrolledReducedSailClaim := Airbender.Trace.Machine.unrolled_reduced_sail

#print axioms Airbender.Trace.Machine.unrolled_reduced_sail

example : Airbender.Trace.Machine.UnifiedSailClaim := Airbender.Trace.Machine.unified_sail

#print axioms Airbender.Trace.Machine.unified_sail

example : Airbender.Bigint.Memory.RVAddressesSoundnessSatisfiableClaim := Airbender.Bigint.Memory.rv_addresses_soundness_satisfiable

#print axioms Airbender.Bigint.Memory.rv_addresses_soundness_satisfiable

example : Airbender.Blake2G.SoundnessSatisfiableClaim := Airbender.Blake2G.soundness_satisfiable

#print axioms Airbender.Blake2G.soundness_satisfiable

example : Airbender.PCState.OutgoingBoundsSatisfiableClaim := Airbender.PCState.outgoing_bounds_satisfiable

#print axioms Airbender.PCState.outgoing_bounds_satisfiable

example : Airbender.Compiler.AddSubCachedArithmeticSatisfiableClaim := Airbender.Compiler.addSub_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.addSub_cached_arithmetic_satisfiable

example : Airbender.Compiler.BigintCachedArithmeticSatisfiableClaim := Airbender.Compiler.bigint_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.bigint_cached_arithmetic_satisfiable

example : Airbender.Compiler.BlakeGCachedArithmeticSatisfiableClaim := Airbender.Compiler.blakeG_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.blakeG_cached_arithmetic_satisfiable

example : Airbender.Compiler.BlakeRoundCachedArithmeticSatisfiableClaim := Airbender.Compiler.blakeRound_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.blakeRound_cached_arithmetic_satisfiable

example : Airbender.Compiler.JumpBranchCachedArithmeticSatisfiableClaim := Airbender.Compiler.jumpBranch_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.jumpBranch_cached_arithmetic_satisfiable

example : Airbender.Compiler.KeccakCachedArithmeticSatisfiableClaim := Airbender.Compiler.keccak_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.keccak_cached_arithmetic_satisfiable

example : Airbender.Compiler.MulDivCachedArithmeticSatisfiableClaim := Airbender.Compiler.mulDiv_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.mulDiv_cached_arithmetic_satisfiable

example : Airbender.Compiler.ShiftBinopCachedArithmeticSatisfiableClaim := Airbender.Compiler.shiftBinop_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.shiftBinop_cached_arithmetic_satisfiable

example : Airbender.Compiler.SubwordMemoryCachedArithmeticSatisfiableClaim := Airbender.Compiler.subwordMemory_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.subwordMemory_cached_arithmetic_satisfiable

example : Airbender.Compiler.UnifiedCachedArithmeticSatisfiableClaim := Airbender.Compiler.unified_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.unified_cached_arithmetic_satisfiable

example : Airbender.Compiler.WordMemoryCachedArithmeticSatisfiableClaim := Airbender.Compiler.wordMemory_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.wordMemory_cached_arithmetic_satisfiable

example : RV.CallsRunSatisfiableClaim := RV.calls_run_satisfiable

#print axioms RV.calls_run_satisfiable

example : RV.BlakeCompressRunSatisfiableClaim := RV.blake_compress_run_satisfiable

#print axioms RV.blake_compress_run_satisfiable

example : RV.BlakeHashRunSatisfiableClaim := RV.blake_hash_run_satisfiable

#print axioms RV.blake_hash_run_satisfiable

example : RV.BlakeCompressRun10SatisfiableClaim := RV.blake_compress_run10_satisfiable

#print axioms RV.blake_compress_run10_satisfiable

example : RV.BlakeHashRun10SatisfiableClaim := RV.blake_hash_run10_satisfiable

#print axioms RV.blake_hash_run10_satisfiable

example : RV.BlakeGRunSatisfiableClaim := RV.blake_g_run_satisfiable

#print axioms RV.blake_g_run_satisfiable

example : RV.BlakeGRun10SatisfiableClaim := RV.blake_g_run10_satisfiable

#print axioms RV.blake_g_run10_satisfiable

example : RV.KeccakSpecial5RunSatisfiableClaim := RV.keccak_special5_run_satisfiable

#print axioms RV.keccak_special5_run_satisfiable

example : RV.KeccakF1600RunSatisfiableClaim := RV.keccak_f1600_run_satisfiable

#print axioms RV.keccak_f1600_run_satisfiable

example : Airbender.Trace.Machine.Native.UnrolledFullFromNativeSatisfiableClaim := Airbender.Trace.Machine.Native.unrolled_full_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native_satisfiable

example : Airbender.Trace.Machine.Native.UnrolledReducedFromNativeSatisfiableClaim := Airbender.Trace.Machine.Native.unrolled_reduced_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native_satisfiable

example : Airbender.Trace.Machine.Native.UnifiedFromNativeSatisfiableClaim := Airbender.Trace.Machine.Native.unified_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.unified_from_native_satisfiable

example : Airbender.PaddingBoundary.ContributionSatisfiableClaim := Airbender.PaddingBoundary.contribution_satisfiable

#print axioms Airbender.PaddingBoundary.contribution_satisfiable

example : RV.ValidUse.BigintReferenceSatisfiableClaim := RV.ValidUse.bigint_reference_satisfiable

#print axioms RV.ValidUse.bigint_reference_satisfiable

example : RV.ValidUse.GReferenceSatisfiableClaim := RV.ValidUse.g_reference_satisfiable

#print axioms RV.ValidUse.g_reference_satisfiable

example : RV.ValidUse.RoundReferenceSatisfiableClaim := RV.ValidUse.round_reference_satisfiable

#print axioms RV.ValidUse.round_reference_satisfiable

example : RV.ValidUse.HashReferenceSatisfiableClaim := RV.ValidUse.hash_reference_satisfiable

#print axioms RV.ValidUse.hash_reference_satisfiable

example : RV.ValidUse.SplitKeccakReferenceSatisfiableClaim := RV.ValidUse.split_keccak_reference_satisfiable

#print axioms RV.ValidUse.split_keccak_reference_satisfiable

example : RV.ValidUse.Special5ReferenceSatisfiableClaim := RV.ValidUse.special5_reference_satisfiable

#print axioms RV.ValidUse.special5_reference_satisfiable

example : Airbender.Trace.Machine.Native.UnrolledFullFromNativeSailClaim := Airbender.Trace.Machine.Native.unrolled_full_from_native_sail

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native_sail

example : Airbender.Trace.Machine.Native.UnrolledReducedFromNativeSailClaim := Airbender.Trace.Machine.Native.unrolled_reduced_from_native_sail

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native_sail

example : Airbender.Trace.Machine.Native.UnifiedFromNativeSailClaim := Airbender.Trace.Machine.Native.unified_from_native_sail

#print axioms Airbender.Trace.Machine.Native.unified_from_native_sail

example : Airbender.Json.ParseSoundSatisfiableClaim := @Airbender.Json.parse_sound_satisfiable

example : Airbender.Json.TextUniqueSatisfiableClaim := @Airbender.Json.text_unique_satisfiable

example : Airbender.DecodeSatisfiableClaim := @Airbender.decode_satisfiable

example : Airbender.PlacementsSatisfiableClaim := @Airbender.placements_satisfiable

example : Airbender.PaddingBoundary.ProductSatisfiableClaim := @Airbender.PaddingBoundary.product_satisfiable

example : Airbender.PaddingBoundary.ProjectionSatisfiableClaim := @Airbender.PaddingBoundary.projection_satisfiable

example : Airbender.Trace.Machine.UnrolledFullUnsignedSatisfiableClaim := @Airbender.Trace.Machine.unrolled_full_unsigned_satisfiable

example : Airbender.Trace.Machine.UnrolledReducedSatisfiableClaim := @Airbender.Trace.Machine.unrolled_reduced_satisfiable

example : Airbender.Trace.Machine.UnifiedSatisfiableClaim := @Airbender.Trace.Machine.unified_satisfiable

example : Airbender.Trace.Machine.PaddedUnrolledFullUnsignedSatisfiableClaim := @Airbender.Trace.Machine.padded_unrolled_full_unsigned_satisfiable

example : Airbender.Trace.Machine.PaddedUnrolledReducedSatisfiableClaim := @Airbender.Trace.Machine.padded_unrolled_reduced_satisfiable

example : Airbender.Trace.Machine.PaddedUnifiedSatisfiableClaim := @Airbender.Trace.Machine.padded_unified_satisfiable

example : Airbender.Trace.Machine.UnrolledHashSegmentationSatisfiableClaim := @Airbender.Trace.Machine.unrolled_hash_segmentation_satisfiable

example : Airbender.Trace.Machine.UnifiedHashSegmentationSatisfiableClaim := @Airbender.Trace.Machine.unified_hash_segmentation_satisfiable

example : Airbender.Trace.Machine.UnrolledCodeHashSegmentationSatisfiableClaim := @Airbender.Trace.Machine.unrolled_code_hash_segmentation_satisfiable

example : Airbender.Trace.Machine.UnifiedCodeHashSegmentationSatisfiableClaim := @Airbender.Trace.Machine.unified_code_hash_segmentation_satisfiable

example : Airbender.Trace.Machine.UnrolledFullUnsignedSailSatisfiableClaim := @Airbender.Trace.Machine.unrolled_full_unsigned_sail_satisfiable

example : Airbender.Trace.Machine.UnrolledReducedSailSatisfiableClaim := @Airbender.Trace.Machine.unrolled_reduced_sail_satisfiable

example : Airbender.Trace.Machine.UnifiedSailSatisfiableClaim := @Airbender.Trace.Machine.unified_sail_satisfiable

example : Airbender.Trace.Machine.Native.UnrolledFullFromNativeSailSatisfiableClaim := @Airbender.Trace.Machine.Native.unrolled_full_from_native_sail_satisfiable

example : Airbender.Trace.Machine.Native.UnrolledReducedFromNativeSailSatisfiableClaim := @Airbender.Trace.Machine.Native.unrolled_reduced_from_native_sail_satisfiable

example : Airbender.Trace.Machine.Native.UnifiedFromNativeSailSatisfiableClaim := @Airbender.Trace.Machine.Native.unified_from_native_sail_satisfiable

example : Airbender.Compiler.KeccakColumnParityCachedDescriptionClaim := @Airbender.Compiler.keccakColumnParity_cached_description

example : Airbender.Compiler.KeccakColumnParityCachedArithmeticClaim := @Airbender.Compiler.keccakColumnParity_cached_arithmetic

example : Airbender.Compiler.KeccakColumnParityCachedArithmeticSatisfiableClaim := @Airbender.Compiler.keccakColumnParity_cached_arithmetic_satisfiable

example : Airbender.Compiler.KeccakThetaRhoCachedDescriptionClaim := @Airbender.Compiler.keccakThetaRho_cached_description

example : Airbender.Compiler.KeccakThetaRhoCachedArithmeticClaim := @Airbender.Compiler.keccakThetaRho_cached_arithmetic

example : Airbender.Compiler.KeccakThetaRhoCachedArithmeticSatisfiableClaim := @Airbender.Compiler.keccakThetaRho_cached_arithmetic_satisfiable

example : Airbender.Compiler.KeccakChi5CachedDescriptionClaim := @Airbender.Compiler.keccakChi5_cached_description

example : Airbender.Compiler.KeccakChi5CachedArithmeticClaim := @Airbender.Compiler.keccakChi5_cached_arithmetic

example : Airbender.Compiler.KeccakChi5CachedArithmeticSatisfiableClaim := @Airbender.Compiler.keccakChi5_cached_arithmetic_satisfiable

example : Airbender.Compiler.NativeWorkerLookups.CachedWorkerLookupSelectorsClaim := @Airbender.Compiler.NativeWorkerLookups.cached_worker_lookup_selectors

example : Airbender.Compiler.NativeWorkerLookups.CachedWorkerLookupSelectorsSatisfiableClaim := @Airbender.Compiler.NativeWorkerLookups.cached_worker_lookup_selectors_satisfiable

#print axioms Airbender.Compiler.cached_worker_certificates_satisfiable

#print axioms Airbender.Compiler.native_standard_worker_row

#print axioms Airbender.Compiler.native_split_worker_row

example : RV.Delegation.BlakeRoundOneHotClaim := RV.Delegation.blake_round_one_hot

#print axioms RV.Delegation.blake_round_one_hot

example : RV.Delegation.BlakeRoundOneHotSatisfiableClaim := RV.Delegation.blake_round_one_hot_satisfiable

#print axioms RV.Delegation.blake_round_one_hot_satisfiable

example : Airbender.RunSailSimulationClaim := Airbender.run_sail_simulation

#print axioms Airbender.run_sail_simulation

example : Airbender.RunSailSimulationSatisfiableClaim := Airbender.run_sail_simulation_satisfiable

#print axioms Airbender.run_sail_simulation_satisfiable

-- Native RAM outputs and padded native targets.

example : Airbender.Compiler.NativeMemory.StateTokenMatchingClaim := @Airbender.Compiler.NativeMemory.state_token_matching

example : Airbender.Compiler.NativeMemory.StateTokenMatchingSatisfiableClaim := @Airbender.Compiler.NativeMemory.state_token_matching_satisfiable

#print axioms Airbender.Compiler.NativeMemory.state_token_matching

#print axioms Airbender.Compiler.NativeMemory.state_token_matching_satisfiable

example : Airbender.Compiler.AddSubCachedMemoryClaim := @Airbender.Compiler.addSub_cached_memory

example : Airbender.Compiler.AddSubCachedMemorySatisfiableClaim := @Airbender.Compiler.addSub_cached_memory_satisfiable

#print axioms Airbender.Compiler.addSub_cached_memory

#print axioms Airbender.Compiler.addSub_cached_memory_satisfiable

example : Airbender.Compiler.JumpBranchCachedMemoryClaim := @Airbender.Compiler.jumpBranch_cached_memory

example : Airbender.Compiler.JumpBranchCachedMemorySatisfiableClaim := @Airbender.Compiler.jumpBranch_cached_memory_satisfiable

#print axioms Airbender.Compiler.jumpBranch_cached_memory

#print axioms Airbender.Compiler.jumpBranch_cached_memory_satisfiable

example : Airbender.Compiler.MulDivCachedMemoryClaim := @Airbender.Compiler.mulDiv_cached_memory

example : Airbender.Compiler.MulDivCachedMemorySatisfiableClaim := @Airbender.Compiler.mulDiv_cached_memory_satisfiable

#print axioms Airbender.Compiler.mulDiv_cached_memory

#print axioms Airbender.Compiler.mulDiv_cached_memory_satisfiable

example : Airbender.Compiler.ShiftBinopCachedMemoryClaim := @Airbender.Compiler.shiftBinop_cached_memory

example : Airbender.Compiler.ShiftBinopCachedMemorySatisfiableClaim := @Airbender.Compiler.shiftBinop_cached_memory_satisfiable

#print axioms Airbender.Compiler.shiftBinop_cached_memory

#print axioms Airbender.Compiler.shiftBinop_cached_memory_satisfiable

example : Airbender.Compiler.SubwordMemoryCachedMemoryClaim := @Airbender.Compiler.subwordMemory_cached_memory

example : Airbender.Compiler.SubwordMemoryCachedMemorySatisfiableClaim := @Airbender.Compiler.subwordMemory_cached_memory_satisfiable

#print axioms Airbender.Compiler.subwordMemory_cached_memory

#print axioms Airbender.Compiler.subwordMemory_cached_memory_satisfiable

example : Airbender.Compiler.WordMemoryCachedMemoryClaim := @Airbender.Compiler.wordMemory_cached_memory

example : Airbender.Compiler.WordMemoryCachedMemorySatisfiableClaim := @Airbender.Compiler.wordMemory_cached_memory_satisfiable

#print axioms Airbender.Compiler.wordMemory_cached_memory

#print axioms Airbender.Compiler.wordMemory_cached_memory_satisfiable

example : Airbender.Compiler.UnifiedCachedMemoryClaim := @Airbender.Compiler.unified_cached_memory

example : Airbender.Compiler.UnifiedCachedMemorySatisfiableClaim := @Airbender.Compiler.unified_cached_memory_satisfiable

#print axioms Airbender.Compiler.unified_cached_memory

#print axioms Airbender.Compiler.unified_cached_memory_satisfiable

example : Airbender.Trace.Machine.Native.PaddedUnrolledFullFromNative := @Airbender.Trace.Machine.Native.padded_unrolled_full_from_native

example : Airbender.Trace.Machine.Native.PaddedUnrolledFullFromNativeSatisfiableClaim := @Airbender.Trace.Machine.Native.padded_unrolled_full_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_full_from_native

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_full_from_native_satisfiable

example : Airbender.Trace.Machine.Native.PaddedUnrolledReducedFromNative := @Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native

example : Airbender.Trace.Machine.Native.PaddedUnrolledReducedFromNativeSatisfiableClaim := @Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native_satisfiable

example : Airbender.Trace.Machine.Native.PaddedUnifiedFromNative := @Airbender.Trace.Machine.Native.padded_unified_from_native

example : Airbender.Trace.Machine.Native.PaddedUnifiedFromNativeSatisfiableClaim := @Airbender.Trace.Machine.Native.padded_unified_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unified_from_native

#print axioms Airbender.Trace.Machine.Native.padded_unified_from_native_satisfiable

example : Airbender.InitsTeardowns.SharedBytesClaim := @Airbender.InitsTeardowns.shared_bytes

#print axioms Airbender.InitsTeardowns.shared_bytes

-- Worker RAM outputs.

example : Airbender.Compiler.BigintCachedMemoryClaim := @Airbender.Compiler.bigint_cached_memory

example : Airbender.Compiler.BigintCachedMemorySatisfiableClaim := @Airbender.Compiler.bigint_cached_memory_satisfiable

example : Airbender.Compiler.BlakeGCachedMemoryClaim := @Airbender.Compiler.blakeG_cached_memory

example : Airbender.Compiler.BlakeGCachedMemorySatisfiableClaim := @Airbender.Compiler.blakeG_cached_memory_satisfiable

example : Airbender.Compiler.BlakeRoundCachedMemoryClaim := @Airbender.Compiler.blakeRound_cached_memory

example : Airbender.Compiler.BlakeRoundCachedMemorySatisfiableClaim := @Airbender.Compiler.blakeRound_cached_memory_satisfiable

example : Airbender.Compiler.KeccakColumnParityCachedMemoryClaim := @Airbender.Compiler.keccakColumnParity_cached_memory

example : Airbender.Compiler.KeccakColumnParityCachedMemorySatisfiableClaim := @Airbender.Compiler.keccakColumnParity_cached_memory_satisfiable

example : Airbender.Compiler.KeccakThetaRhoCachedMemoryClaim := @Airbender.Compiler.keccakThetaRho_cached_memory

example : Airbender.Compiler.KeccakThetaRhoCachedMemorySatisfiableClaim := @Airbender.Compiler.keccakThetaRho_cached_memory_satisfiable

example : Airbender.Compiler.KeccakChi5CachedMemoryClaim := @Airbender.Compiler.keccakChi5_cached_memory

example : Airbender.Compiler.KeccakChi5CachedMemorySatisfiableClaim := @Airbender.Compiler.keccakChi5_cached_memory_satisfiable

#print axioms Airbender.Compiler.bigint_cached_memory

#print axioms Airbender.Compiler.bigint_cached_memory_satisfiable

example : Airbender.MachineRunIsSequentialClaim := Airbender.machine_run_is_sequential

#print axioms Airbender.machine_run_is_sequential

example : Airbender.MachineRunIsSequentialSatisfiableClaim := Airbender.machine_run_is_sequential_satisfiable

#print axioms Airbender.machine_run_is_sequential_satisfiable

example : Airbender.Bigint.SetupImportClaim := @Airbender.Bigint.setup_import

#print axioms Airbender.Bigint.setup_import

example : Airbender.Blake2G.Control.SetupImportClaim := @Airbender.Blake2G.Control.setup_import

#print axioms Airbender.Blake2G.Control.setup_import

example : Airbender.Keccak.Controller.SetupImportClaim := @Airbender.Keccak.Controller.setup_import

#print axioms Airbender.Keccak.Controller.setup_import

example : Airbender.Blake2Round.SetupImportClaim := @Airbender.Blake2Round.setup_import

#print axioms Airbender.Blake2Round.setup_import

example : Airbender.Compiler.NativeWorkerSetup.SetupImportClaim := @Airbender.Compiler.NativeWorkerSetup.setup_import

#print axioms Airbender.Compiler.NativeWorkerSetup.setup_import

example : Airbender.Verification.ShiftBinopImportClaim := @Airbender.Verification.shift_binop_import

#print axioms Airbender.Verification.shift_binop_import

example : Airbender.Compiler.NativeFixedRows.AddSubImportClaim := @Airbender.Compiler.NativeFixedRows.add_sub_import

#print axioms Airbender.Compiler.NativeFixedRows.add_sub_import

example : Airbender.Compiler.NativeFixedRows.JumpBranchImportClaim := @Airbender.Compiler.NativeFixedRows.jump_branch_import

#print axioms Airbender.Compiler.NativeFixedRows.jump_branch_import

example : Airbender.Compiler.NativeFixedRows.MulDivImportClaim := @Airbender.Compiler.NativeFixedRows.mul_div_import

#print axioms Airbender.Compiler.NativeFixedRows.mul_div_import

example : Airbender.Compiler.NativeFixedRows.WordMemoryImportClaim := @Airbender.Compiler.NativeFixedRows.word_memory_import

#print axioms Airbender.Compiler.NativeFixedRows.word_memory_import

example : Airbender.Compiler.NativeSetups.Range13ImportClaim := @Airbender.Compiler.NativeSetups.range13_import

#print axioms Airbender.Compiler.NativeSetups.range13_import

example : Airbender.Compiler.NativeSetups.CPURangesImportClaim := @Airbender.Compiler.NativeSetups.cpu_ranges_import

#print axioms Airbender.Compiler.NativeSetups.cpu_ranges_import

example : Airbender.Compiler.NativeFixedRows.SubwordMemoryImportClaim := @Airbender.Compiler.NativeFixedRows.subword_memory_import

#print axioms Airbender.Compiler.NativeFixedRows.subword_memory_import

example : Airbender.Compiler.NativeFixedRows.UnifiedImportClaim := @Airbender.Compiler.NativeFixedRows.unified_import

#print axioms Airbender.Compiler.NativeFixedRows.unified_import

example : Airbender.Keccak.Split.ColumnParity.SetupImportClaim := @Airbender.Keccak.Split.ColumnParity.setup_import

#print axioms Airbender.Keccak.Split.ColumnParity.setup_import

example : Airbender.Keccak.Split.ThetaRho.SetupImportClaim := @Airbender.Keccak.Split.ThetaRho.setup_import

#print axioms Airbender.Keccak.Split.ThetaRho.setup_import

example : Airbender.Keccak.Split.Chi5.SetupImportClaim := @Airbender.Keccak.Split.Chi5.setup_import

#print axioms Airbender.Keccak.Split.Chi5.setup_import

#print axioms Airbender.Compiler.blakeG_cached_memory

#print axioms Airbender.Compiler.blakeG_cached_memory_satisfiable

#print axioms Airbender.Compiler.blakeRound_cached_memory

#print axioms Airbender.Compiler.blakeRound_cached_memory_satisfiable

#print axioms Airbender.Compiler.keccakColumnParity_cached_memory

#print axioms Airbender.Compiler.keccakColumnParity_cached_memory_satisfiable

#print axioms Airbender.Compiler.keccakThetaRho_cached_memory

#print axioms Airbender.Compiler.keccakThetaRho_cached_memory_satisfiable

#print axioms Airbender.Compiler.keccakChi5_cached_memory

#print axioms Airbender.Compiler.keccakChi5_cached_memory_satisfiable

-- RAM permutation composition.

example : Airbender.Compiler.UnrolledMemoryCompositionClaim := @Airbender.Compiler.unrolled_memory_composition

example : Airbender.Compiler.UnrolledMemoryCompositionSatisfiableClaim :=
  @Airbender.Compiler.unrolled_memory_composition_satisfiable

example : Airbender.Compiler.UnifiedMemoryCompositionClaim := @Airbender.Compiler.unified_memory_composition

example : Airbender.Compiler.UnifiedMemoryCompositionSatisfiableClaim :=
  @Airbender.Compiler.unified_memory_composition_satisfiable

#print axioms Airbender.Compiler.unrolled_memory_composition

#print axioms Airbender.Compiler.unrolled_memory_composition_satisfiable

#print axioms Airbender.Compiler.unified_memory_composition

#print axioms Airbender.Compiler.unified_memory_composition_satisfiable

-- Certificate RAM outputs.

example : Airbender.Compiler.ProgramCertificateRamProductsClaim := @Airbender.Compiler.program_certificate_ram_products

example : Airbender.Compiler.ProgramCertificateRamProductsSatisfiableClaim := @Airbender.Compiler.program_certificate_ram_products_satisfiable

example : Airbender.Compiler.UnifiedCertificateRamProductsClaim := @Airbender.Compiler.unified_certificate_ram_products

example : Airbender.Compiler.UnifiedCertificateRamProductsSatisfiableClaim := @Airbender.Compiler.unified_certificate_ram_products_satisfiable

example : Airbender.Compiler.WorkerCertificateRamProductsClaim := @Airbender.Compiler.worker_certificate_ram_products

example : Airbender.Compiler.WorkerCertificateRamProductsSatisfiableClaim := @Airbender.Compiler.worker_certificate_ram_products_satisfiable

#print axioms Airbender.Compiler.program_certificate_ram_products

#print axioms Airbender.Compiler.program_certificate_ram_products_satisfiable

#print axioms Airbender.Compiler.unified_certificate_ram_products

#print axioms Airbender.Compiler.unified_certificate_ram_products_satisfiable

#print axioms Airbender.Compiler.worker_certificate_ram_products

#print axioms Airbender.Compiler.worker_certificate_ram_products_satisfiable

-- Native targets with the single RAM permutation.

example : Airbender.Trace.Machine.Native.UnrolledFullFromNativePermutation := @Airbender.Trace.Machine.Native.unrolled_full_from_native_permutation

example : Airbender.Trace.Machine.Native.UnrolledFullFromNativePermutationSatisfiableClaim := @Airbender.Trace.Machine.Native.unrolled_full_from_native_permutation_satisfiable

example : Airbender.Trace.Machine.Native.UnrolledReducedFromNativePermutation := @Airbender.Trace.Machine.Native.unrolled_reduced_from_native_permutation

example : Airbender.Trace.Machine.Native.UnrolledReducedFromNativePermutationSatisfiableClaim := @Airbender.Trace.Machine.Native.unrolled_reduced_from_native_permutation_satisfiable

example : Airbender.Trace.Machine.Native.UnifiedFromNativePermutation := @Airbender.Trace.Machine.Native.unified_from_native_permutation

example : Airbender.Trace.Machine.Native.UnifiedFromNativePermutationSatisfiableClaim := @Airbender.Trace.Machine.Native.unified_from_native_permutation_satisfiable

example : Airbender.Trace.Machine.Native.PaddedUnrolledFullFromNativePermutation := @Airbender.Trace.Machine.Native.padded_unrolled_full_from_native_permutation

example : Airbender.Trace.Machine.Native.PaddedUnrolledFullFromNativePermutationSatisfiableClaim := @Airbender.Trace.Machine.Native.padded_unrolled_full_from_native_permutation_satisfiable

example : Airbender.Trace.Machine.Native.PaddedUnrolledReducedFromNativePermutation := @Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native_permutation

example : Airbender.Trace.Machine.Native.PaddedUnrolledReducedFromNativePermutationSatisfiableClaim := @Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native_permutation_satisfiable

example : Airbender.Trace.Machine.Native.PaddedUnifiedFromNativePermutation := @Airbender.Trace.Machine.Native.padded_unified_from_native_permutation

example : Airbender.Trace.Machine.Native.PaddedUnifiedFromNativePermutationSatisfiableClaim := @Airbender.Trace.Machine.Native.padded_unified_from_native_permutation_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native_permutation

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native_permutation_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native_permutation

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native_permutation_satisfiable

#print axioms Airbender.Trace.Machine.Native.unified_from_native_permutation

#print axioms Airbender.Trace.Machine.Native.unified_from_native_permutation_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_full_from_native_permutation

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_full_from_native_permutation_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native_permutation

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native_permutation_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unified_from_native_permutation

#print axioms Airbender.Trace.Machine.Native.padded_unified_from_native_permutation_satisfiable

example : Airbender.InitsTeardowns.SharedBytesSatisfiableClaim := @Airbender.InitsTeardowns.shared_bytes_satisfiable

#print axioms Airbender.InitsTeardowns.shared_bytes_satisfiable

example : Airbender.UnifiedReduced.Proth120.ArtifactImportClaim := @Airbender.UnifiedReduced.Proth120.artifact_import

#print axioms Airbender.UnifiedReduced.Proth120.artifact_import

example : Airbender.UnifiedReduced.Proth120.ClockAdvanceClaim := @Airbender.UnifiedReduced.Proth120.clock_advance

#print axioms Airbender.UnifiedReduced.Proth120.clock_advance

example : Airbender.UnifiedReduced.Proth120.ClockAdvanceSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.clock_advance_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.clock_advance_satisfiable

example : Airbender.UnifiedReduced.Proth120.ModularResultClaim := @Airbender.UnifiedReduced.Proth120.modular_result

#print axioms Airbender.UnifiedReduced.Proth120.modular_result

example : Airbender.UnifiedReduced.Proth120.ModularResultSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.modular_result_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.modular_result_satisfiable

example : Airbender.UnifiedReduced.Proth120.WindowTokensClaim := @Airbender.UnifiedReduced.Proth120.window_tokens

#print axioms Airbender.UnifiedReduced.Proth120.window_tokens

example : Airbender.UnifiedReduced.Proth120.WindowTokensSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.window_tokens_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.window_tokens_satisfiable

example : Airbender.UnifiedReduced.Proth120.RowSoundnessClaim := @Airbender.UnifiedReduced.Proth120.row_soundness

#print axioms Airbender.UnifiedReduced.Proth120.row_soundness

example : Airbender.UnifiedReduced.Proth120.RowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.row_soundness_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.row_soundness_satisfiable

example : Airbender.UnifiedReduced.Proth120.NativeImportClaim := @Airbender.UnifiedReduced.Proth120.native_import

#print axioms Airbender.UnifiedReduced.Proth120.native_import

example : Airbender.UnifiedReduced.Proth120.NativeArithmeticClaim := @Airbender.UnifiedReduced.Proth120.native_arithmetic

#print axioms Airbender.UnifiedReduced.Proth120.native_arithmetic

example : Airbender.UnifiedReduced.Proth120.NativeArithmeticSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.native_arithmetic_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.native_arithmetic_satisfiable

example : Airbender.UnifiedReduced.Proth120.NativeRowClaim := @Airbender.UnifiedReduced.Proth120.native_row

#print axioms Airbender.UnifiedReduced.Proth120.native_row

example : Airbender.UnifiedReduced.Proth120.NativeRowSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.native_row_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.native_row_satisfiable

example : Airbender.UnifiedReduced.Proth120.NativeStepSoundnessClaim := @Airbender.UnifiedReduced.Proth120.native_step_soundness

#print axioms Airbender.UnifiedReduced.Proth120.native_step_soundness

example : Airbender.UnifiedReduced.Proth120.NativeStepSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.native_step_soundness_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.native_step_soundness_satisfiable

example : Airbender.UnifiedReduced.Proth120.TraceSoundnessClaim := @Airbender.UnifiedReduced.Proth120.trace_soundness

#print axioms Airbender.UnifiedReduced.Proth120.trace_soundness

example : Airbender.UnifiedReduced.Proth120.TraceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.trace_soundness_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.trace_soundness_satisfiable

example : Airbender.UnifiedReduced.Proth120.NativeTraceSoundnessClaim := @Airbender.UnifiedReduced.Proth120.native_trace_soundness

#print axioms Airbender.UnifiedReduced.Proth120.native_trace_soundness

example : Airbender.UnifiedReduced.Proth120.NativeTraceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.native_trace_soundness_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.native_trace_soundness_satisfiable

example : Airbender.UnifiedReduced.Proth120.CSRRowSoundnessClaim := @Airbender.UnifiedReduced.Proth120.csr_row_soundness

#print axioms Airbender.UnifiedReduced.Proth120.csr_row_soundness

example : Airbender.UnifiedReduced.Proth120.CSRRowSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.csr_row_soundness_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.csr_row_soundness_satisfiable

example : Airbender.UnifiedReduced.Proth120.PaddedTraceSoundnessClaim := @Airbender.UnifiedReduced.Proth120.padded_trace_soundness

#print axioms Airbender.UnifiedReduced.Proth120.padded_trace_soundness

example : Airbender.UnifiedReduced.Proth120.PaddedTraceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.padded_trace_soundness_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.padded_trace_soundness_satisfiable

example : Airbender.UnifiedReduced.Modular.BabyBearResultClaim := @Airbender.UnifiedReduced.Modular.babyBear_result

#print axioms Airbender.UnifiedReduced.Modular.babyBear_result

example : Airbender.UnifiedReduced.Modular.BabyBearResultSatisfiableClaim := @Airbender.UnifiedReduced.Modular.babyBear_result_satisfiable

#print axioms Airbender.UnifiedReduced.Modular.babyBear_result_satisfiable

example : Airbender.UnifiedReduced.Proth120.ExecutionCompletenessClaim := @Airbender.UnifiedReduced.Proth120.execution_completeness
#print axioms Airbender.UnifiedReduced.Proth120.execution_completeness
example : Airbender.UnifiedReduced.Proth120.ExecutionCompletenessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.execution_completeness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.execution_completeness_satisfiable

example : Airbender.UnifiedReduced.BabyBear.ExecutionCompletenessClaim := @Airbender.UnifiedReduced.BabyBear.execution_completeness
#print axioms Airbender.UnifiedReduced.BabyBear.execution_completeness
example : Airbender.UnifiedReduced.BabyBear.ExecutionCompletenessSatisfiableClaim := @Airbender.UnifiedReduced.BabyBear.execution_completeness_satisfiable
#print axioms Airbender.UnifiedReduced.BabyBear.execution_completeness_satisfiable

example : Airbender.UnifiedReduced.Proth120.InlineTraceSoundnessClaim := @Airbender.UnifiedReduced.Proth120.inline_trace_soundness
#print axioms Airbender.UnifiedReduced.Proth120.inline_trace_soundness
example : Airbender.UnifiedReduced.Proth120.InlineTraceSoundnessSatisfiableClaim := @Airbender.UnifiedReduced.Proth120.inline_trace_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.inline_trace_soundness_satisfiable

example : Airbender.Compiler.WorkerCompleteness.BigintCompletenessClaim := @Airbender.Compiler.WorkerCompleteness.bigint_complete
example : Airbender.Compiler.WorkerCompleteness.BigintCompletenessSatisfiableClaim := @Airbender.Compiler.WorkerCompleteness.bigint_complete_satisfiable

example : Airbender.Compiler.WorkerCompleteness.BlakeGCompletenessClaim := @Airbender.Compiler.WorkerCompleteness.blakeG_complete
example : Airbender.Compiler.WorkerCompleteness.BlakeGCompletenessSatisfiableClaim := @Airbender.Compiler.WorkerCompleteness.blakeG_complete_satisfiable

example : Airbender.Compiler.WorkerCompleteness.BlakeRoundCompletenessClaim := @Airbender.Compiler.WorkerCompleteness.blakeRound_complete
example : Airbender.Compiler.WorkerCompleteness.BlakeRoundCompletenessSatisfiableClaim := @Airbender.Compiler.WorkerCompleteness.blakeRound_complete_satisfiable

example : Airbender.Compiler.WorkerCompleteness.Split.ParityCompletenessClaim := @Airbender.Compiler.WorkerCompleteness.Split.parity_complete
example : Airbender.Compiler.WorkerCompleteness.Split.ParityCompletenessSatisfiableClaim := @Airbender.Compiler.WorkerCompleteness.Split.parity_complete_satisfiable

example : Airbender.Compiler.WorkerCompleteness.Split.ThetaRhoCompletenessClaim := @Airbender.Compiler.WorkerCompleteness.Split.thetaRho_complete
example : Airbender.Compiler.WorkerCompleteness.Split.ThetaRhoCompletenessSatisfiableClaim := @Airbender.Compiler.WorkerCompleteness.Split.thetaRho_complete_satisfiable

example : Airbender.Compiler.WorkerCompleteness.Split.Chi5CompletenessClaim := @Airbender.Compiler.WorkerCompleteness.Split.chi5_complete
example : Airbender.Compiler.WorkerCompleteness.Split.Chi5CompletenessSatisfiableClaim := @Airbender.Compiler.WorkerCompleteness.Split.chi5_complete_satisfiable

example : Airbender.Compiler.LegacyCompleteness.CompletenessClaim := @Airbender.Compiler.LegacyCompleteness.completeness
example : Airbender.Compiler.LegacyCompleteness.CompletenessSatisfiableClaim := @Airbender.Compiler.LegacyCompleteness.completeness_satisfiable

example : Airbender.InitsTeardowns.Native.Completeness.CompletenessClaim := @Airbender.InitsTeardowns.Native.Completeness.completeness
example : Airbender.InitsTeardowns.Native.Completeness.CompletenessSatisfiableClaim := @Airbender.InitsTeardowns.Native.Completeness.completeness_satisfiable

example : Airbender.Compiler.CPUCompleteness.AddSubArithmeticCompletenessClaim := @Airbender.Compiler.CPUCompleteness.addSub_arithmetic_complete
example : Airbender.Compiler.CPUCompleteness.AddSubArithmeticCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.addSub_arithmetic_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.AddSubModularCompletenessClaim := @Airbender.Compiler.CPUCompleteness.addSub_modular_complete
example : Airbender.Compiler.CPUCompleteness.AddSubModularCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.addSub_modular_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.AddSubInputCompletenessClaim := @Airbender.Compiler.CPUCompleteness.addSub_input_complete
example : Airbender.Compiler.CPUCompleteness.AddSubInputCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.addSub_input_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.AddSubDiscardCompletenessClaim := @Airbender.Compiler.CPUCompleteness.addSub_discard_complete
example : Airbender.Compiler.CPUCompleteness.AddSubDiscardCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.addSub_discard_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.AddSubCallerCompletenessClaim := @Airbender.Compiler.CPUCompleteness.addSub_caller_complete
example : Airbender.Compiler.CPUCompleteness.AddSubCallerCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.addSub_caller_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.WordLoadCompletenessClaim := @Airbender.Compiler.CPUCompleteness.wordMemory_load_complete
example : Airbender.Compiler.CPUCompleteness.WordLoadCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.wordMemory_load_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.WordStoreCompletenessClaim := @Airbender.Compiler.CPUCompleteness.wordMemory_store_complete
example : Airbender.Compiler.CPUCompleteness.WordStoreCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.wordMemory_store_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.JumpCompletenessClaim := @Airbender.Compiler.CPUCompleteness.jumpBranchSlt_jump_complete

example : Airbender.Compiler.CPUCompleteness.JumpCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.jumpBranchSlt_jump_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.BranchCompletenessClaim := @Airbender.Compiler.CPUCompleteness.jumpBranchSlt_branch_complete

example : Airbender.Compiler.CPUCompleteness.BranchCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.jumpBranchSlt_branch_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.ComparisonCompletenessClaim := @Airbender.Compiler.CPUCompleteness.jumpBranchSlt_comparison_complete

example : Airbender.Compiler.CPUCompleteness.ComparisonCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.jumpBranchSlt_comparison_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.ShiftBinopCompletenessClaim := @Airbender.Compiler.CPUCompleteness.shiftBinop_complete
example : Airbender.Compiler.CPUCompleteness.ShiftBinopCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.shiftBinop_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.SubwordMemoryCompletenessClaim := @Airbender.Compiler.CPUCompleteness.subwordMemory_complete
example : Airbender.Compiler.CPUCompleteness.SubwordMemoryCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.subwordMemory_complete_satisfiable

example : Airbender.Compiler.CPUCompleteness.MulDivCompletenessClaim := @Airbender.Compiler.CPUCompleteness.mulDiv_complete
example : Airbender.Compiler.CPUCompleteness.MulDivCompletenessSatisfiableClaim := @Airbender.Compiler.CPUCompleteness.mulDiv_complete_satisfiable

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
import Proven.Trace.Construction.UnifiedMixedNativeWitness
import Proven.UnifiedReduced.Standard.ConstructedInputs
import Proven.Bigint.Construction.MemoryWitness
import Proven.Blake2G.Construction.MemoryWitness
import Proven.Blake2Round.Construction.MemoryWitness
import Proven.UnifiedReduced.Caller.Construction.Witness
import Proven.Blake2G.Construction.Witness
import Proven.Blake2Round.Construction.Witness
import Proven.Trace.Construction.UnifiedCompletenessWitness
import Proven.Trace.Construction.FieldPathBuilder
import Proven.Trace.Construction.FieldPathStream
import Proven.Trace.Construction.FieldPathNative
import Proven.Compiler.UnifiedRowCompletenessWitness
import Proven.NonVacuous.Blake2RoundSpan.FlagsWitness
import Proven.Bigint.Construction.Witness
import Proven.Final.Trace.UnifiedReduced.Proth120Completeness
import Proven.Compiler.WorkerWitnesses.Parameterized
import Proven.Trace.Construction.CellCSRWitness
import Proven.Trace.Construction.CellMemoryWitness
import Proven.UnifiedReduced.Standard.Construction.Memory.Witness
import Proven.Trace.Construction.RegisterControlWitness
import Proven.Trace.Construction.RegisterComparisonWitness
import Proven.Trace.Construction.RegisterShiftWitness
import Proven.Trace.Construction.RegisterRotateWitness
import Proven.Trace.Construction.RegisterImmediateWitness
import Proven.Trace.Construction.RegisterBinaryWitness
import Proven.Trace.Construction.RegisterCompletenessWitness
import Proven.UnifiedReduced.Standard.Execution
import Proven.Trace.Construction.Memory
import Proven.Trace.Construction.Execution
import Proven.Trace.Construction.TimedMemory
import Proven.Trace.Construction.TokenAssembly
import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Witness
import Proven.UnifiedReduced.Modular.FrameConstruction.Row
import Proven.UnifiedReduced.Modular.FrameConstruction.AllRegisters
import Proven.UnifiedReduced.Standard.Construction.Nop.Witness
import Proven.Compiler.Proth120NativeCompleteness
import Proven.Compiler.Proth120RowCompleteness
import Proven.UnifiedReduced.Modular.Construction
import Proven.UnifiedReduced.Modular.NativeCompleteness
import Proven.Compiler.UnifiedArithmeticCompleteness
import Proven.UnifiedReduced.Standard.CompletenessLimits
import Proven.UnifiedReduced.Standard.CompletenessCounterexample
import Proven.Final.Circuits.UnifiedReduced.Modular
import Proven.Compiler.Proth120Memory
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
import Proven.Final.Compiler.CPUCertificates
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
import Proven.AddSub.Modular.RVArithmetic
import Proven.Final.Helpers.Context.VerifierBoundary.Theorems
import Checks.Restatements
import Proven.AddSub.RVTraceSoundness
import Proven.Final.Circuits.AddSub.RVTheorems
import Proven.Final.Circuits.JumpBranchSlt.RVTheorems
import Proven.Final.ISA.Theorems
import Proven.Final.ISA.DelegationRuns
import Proven.Final.ISA.Vectors
import Proven.Final.Trace.Delegation.RVTheorems
import Proven.Final.Trace.Workers.Blake2G.RVTheorems
import Proven.Final.Trace.Workers.Blake2Round.RVTheorems
import Proven.Final.Trace.Workers.Keccak.RVTheorems
import Proven.Final.Trace.Workers.KeccakSplit.RVTheorems
import Proven.Final.Circuits.Bigint.RVTheorems
import Proven.Final.Trace.Workers.Bigint.RVTheorems
import Proven.Final.Circuits.AddSub.RVCallerTheorems
import Proven.Final.Trace.Delegation.RVCallerTheorems
import Human.ISA.Sail.Theorems
import Proven.Final.Circuits.MulDiv.RVTheorems
import Proven.Final.Circuits.ShiftBinop.RVTheorems
import Proven.Final.Trace.RVSoundness
import Proven.Final.Trace.ZeroTimestamp
import Proven.Final.Trace.WritesRangeChecked
import Proven.Final.Trace.TeardownBounds
import Proven.Final.Circuits.InitsTeardowns.Theorems
import Proven.AddSub.ArtifactChecks
import Proven.MulDiv.ArtifactChecks
import Proven.ShiftBinop.ArtifactChecks
import Proven.WordMemory.ArtifactChecks
import Proven.SubwordMemory.ArtifactChecks
import Proven.UnifiedReduced.ArtifactChecks
import Proven.JumpBranchSlt.ArtifactChecks
import Proven.Keccak.ArtifactChecks
import Proven.Blake2G.ArtifactChecks
import Proven.Blake2Round.ArtifactChecks
import Proven.Bigint.ArtifactChecks
import Tests.TransferSplit
import Proven.UnifiedReduced.Delegation
import Proven.UnifiedReduced.ControlContext
import Human.Circuits.JumpBranchSlt.Jump
import Human.Circuits.WordMemory.Output
import Human.Trace.UnifiedReduced.PreparedRoundWindows
import Proven.AddSub
import Proven.Arithmetic.ShiftAssembly
import Proven.Arithmetic.SignExtend
import Proven.Arithmetic.WordRotation
import Proven.Blake2G.CallGroups
import Proven.Blake2G.PhysicalWords
import Proven.Delegation.NativeSegments
import Proven.Delegation.RequestWindows
import Proven.Delegation.SharedOperations
import Proven.Delegation.WorkerProjection
import Proven.JumpBranchSlt.Branch
import Proven.JumpBranchSlt.Jump
import Proven.Keccak.CallPermutation
import Proven.Trace.BytePorts
import Proven.Trace.CompositionCore
import Proven.Trace.ROMView
import Proven.Trace.WindowCounts
import Proven.UnifiedReduced.WordROM
import Proven.Bigint.Addresses
import Tests.UnifiedDelegation
import Tests.ControlPreparation
import Tests.DelegationROMBoundary
import Tests.DelegationMixedMemory
import Tests.DelegationSharedMemory
import Human.Helpers.Core.BabyBearPrime
import Proven.Trace.RowContext
import Proven.UnifiedReduced.Values
import Tests.DelegationOperationEffects
import Tests.DelegationCaller
import Tests.DelegationZeroInvocation
import Proven.Blake2G.StateCells
import Proven.Delegation.IndexedPaths
import Proven.Keccak.StateCells
import Proven.Keccak.CallPorts
import Proven.Keccak.CallHistory
import Proven.Blake2Round.CallGroups
import Tests.KeccakSchedule
import Tests.Blake2RoundCall
import Tests.Blake2Compression
import Proven.Delegation.IntervalFold
import Proven.Keccak.DeferredIota
import Proven.ShiftBinop.Ports
import Human.Circuits.UnifiedReduced.Tables.Setup
import Human.Circuits.UnifiedReduced.Decoder
import Tests.KeccakController
import Proven.Arithmetic.WordBytes
import Tests.BigintMemory

import Proven.SubwordMemory.Stores
import Proven.WordMemory
import Proven.AddSub.Timestamp
import Proven.AddSub.Selectors
import Proven.ShiftBinop.Shifts
import Proven.Final.Circuits.WordMemory.RVTheorems
import Proven.Final.Circuits.SubwordMemory.RVTheorems
import Proven.Final.Trace.UnifiedReduced.RVTheorems
import Proven.Final.Trace.Families.AddSub.RVTheorems
import Proven.Final.Trace.Families.JumpBranchSlt.RVTheorems
import Proven.Final.Trace.Families.MulDiv.RVTheorems
import Proven.Final.Trace.Families.ShiftBinop.RVTheorems
import Proven.Final.Trace.Families.SubwordMemory.RVTheorems
import Tests.Comparison
import Tests.NonDeterminism
import Tests.Blake2G
import Tests.Blake2GMemory
import Tests.Blake2Round
import Tests.Bigint
import Tests.BigintAbi
import Tests.BigintMultiplication
import Tests.BigintAddresses
import Tests.Keccak
import Tests.KeccakTheta
import Tests.KeccakChi
import Tests.KeccakIota
import Tests.KeccakMix
import Tests.KeccakRho
import Tests.KeccakFixedTables
import Tests.KeccakControlUpdate
import Tests.DelegationTimestamps
import Tests.DelegationMemory
import Clean.Specs.Keccak256
import Human.Import.BabyBear
import Human.Import.Coefficients
import Proven.Final.Trace.UnifiedReduced.RVCallerTheorems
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
import Proven.Final.Trace.UnifiedReduced.RVChainOfSequence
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
import Proven.Final.Circuits.Bigint.Setup
import Proven.Final.Circuits.Blake2G.Setup
import Proven.Final.Circuits.Keccak.Setup
import Proven.Final.Circuits.Blake2Round.Setup
import Proven.Final.Circuits.KeccakSplit.ColumnParity.Setup
import Proven.Final.Circuits.KeccakSplit.ThetaRho.Setup
import Proven.Final.Circuits.KeccakSplit.Chi5.Setup
import Proven.Final.Compiler.WorkerSetup
import Proven.Final.Compiler.FixedRows

-- Architectural mixed execution construction and the unchanged native soundness interface.
#print axioms Airbender.UnifiedReduced.Standard.evidence_of_constructed_inputs
#print axioms Airbender.UnifiedReduced.Standard.execution_of_constructed_inputs
#print axioms Airbender.Trace.Construction.WorkerInvocation.agreement_of_exec
#print axioms Airbender.Trace.Construction.WorkerInvocation.Certificate.memory_steps
#print axioms Airbender.Trace.Construction.WorkerInvocation.Certificate.consistent_next
#print axioms Airbender.Trace.Construction.CallerCycle.memory_steps
#print axioms Airbender.Trace.Construction.CallerCycle.consistent_next
#print axioms Airbender.Trace.Construction.CallerCycle.request
#print axioms Airbender.Trace.Construction.WorkerDomain.Spec.invocation
#print axioms Airbender.Trace.Construction.UnifiedCycle.Certificate.native
#print axioms Airbender.Trace.Construction.UnifiedCycle.Certificate.transfers
#print axioms Airbender.Trace.Construction.UnifiedCycle.Certificate.memory
#print axioms Airbender.Trace.Construction.UnifiedCycle.Certificate.requests
#print axioms Airbender.Trace.Construction.UnifiedCycle.Path.states
#print axioms Airbender.Trace.Construction.UnifiedCycle.Path.memory
#print axioms Airbender.Trace.Construction.UnifiedCycle.Path.requests
#print axioms Airbender.Trace.Construction.UnifiedCycle.Path.native_rows
#print axioms Airbender.Trace.Construction.UnifiedCycle.Path.stream
#print axioms Airbender.Trace.Construction.UnifiedCycle.build_path
#print axioms Airbender.Trace.Construction.UnifiedBoundary.boot_of_states
#print axioms Airbender.Trace.Construction.UnifiedMixedBoundary.arguments
#print axioms Airbender.Trace.Construction.UnifiedMixedBoundary.native_inputs_of_path
#print axioms Airbender.Trace.Construction.UnifiedMixedBoundary.native_of_path
#print axioms Airbender.Trace.Construction.UnifiedMixedBoundary.complete
#print axioms Airbender.Trace.Construction.UnifiedMixedAdmissibility.admissible
#print axioms Airbender.UnifiedReduced.BabyBear.execution_completeness
#print axioms Airbender.UnifiedReduced.BabyBear.execution_completeness_satisfiable
#print axioms Airbender.Trace.Construction.UnifiedMixedWitness.admissible
#print axioms Airbender.Trace.Construction.UnifiedMixedWitness.final_values
#print axioms Airbender.Trace.Construction.UnifiedMixedWitness.native_complete
#print axioms Airbender.Trace.Construction.UnifiedMixedWitness.unexecuted_special5_complete
#print axioms Airbender.Bigint.Construction.MemoryFrame.invocation
#print axioms Airbender.Blake2G.Construction.MemoryFrame.invocation
#print axioms Airbender.Blake2Round.Construction.MemoryFrame.invocation

-- Constructed worker histories, actual architectural ports and guest calls.
#print axioms Airbender.Trace.Construction.ScheduledWrites.history
#print axioms Airbender.Trace.Construction.ScheduledWrites.native_events
#print axioms Airbender.Trace.Construction.IndependentWrites.timed_edges_snapshot
#print axioms Airbender.Trace.Construction.IndependentWrites.final_contents
#print axioms Airbender.Trace.Construction.WorkerSchedule.ReadFootprint.memory_steps
#print axioms Airbender.Trace.Construction.WorkerSchedule.ReadFootprint.port_observations
#print axioms Airbender.Trace.Construction.WorkerSchedule.ReadFootprint.native_history
#print axioms Airbender.Trace.Construction.WorkerSchedule.bigint_exec
#print axioms Airbender.Trace.Construction.WorkerSchedule.blake_g_exec
#print axioms Airbender.Trace.Construction.WorkerSchedule.blake_round_exec
#print axioms Airbender.Bigint.Construction.MemoryFrame.input_valid
#print axioms Airbender.Bigint.Construction.MemoryFrame.footprint
#print axioms Airbender.Bigint.Construction.MemoryFrame.executes
#print axioms Airbender.Bigint.Construction.MemoryFrame.Witness.native_and_call
#print axioms Airbender.Blake2G.Construction.MemoryFrame.input_valid
#print axioms Airbender.Blake2G.Construction.MemoryFrame.footprint
#print axioms Airbender.Blake2G.Construction.MemoryFrame.executes
#print axioms Airbender.Blake2G.Construction.MemoryFrame.Witness.native_and_call
#print axioms Airbender.Blake2Round.Construction.MemoryFrame.input_valid
#print axioms Airbender.Blake2Round.Construction.MemoryFrame.footprint
#print axioms Airbender.Blake2Round.Construction.MemoryFrame.executes
#print axioms Airbender.Blake2Round.Construction.MemoryFrame.Witness.native_and_call

-- Pinned Clean compatibility proofs and the unchanged Keccak reference.
#print axioms Airbender.UnifiedReduced.Caller.Construction.source_holds
#print axioms Airbender.UnifiedReduced.Caller.Construction.source_holds_at
#print axioms Airbender.UnifiedReduced.Caller.Construction.native
#print axioms Airbender.UnifiedReduced.Caller.Construction.native_row
#print axioms Airbender.UnifiedReduced.Caller.Construction.request
#print axioms Airbender.UnifiedReduced.Caller.Construction.memory_steps
#print axioms Airbender.UnifiedReduced.Caller.Construction.Witness.native_row

#print axioms Airbender.Trace.Construction.WorkerClock.previous_fields
#print axioms Airbender.Trace.Construction.WorkerClock.port_clocks
#print axioms Airbender.Trace.Construction.WorkerClock.eval_frame
#print axioms Airbender.Trace.Construction.WorkerClock.borrow_assert
#print axioms Airbender.Blake2G.Construction.holds
#print axioms Airbender.Blake2G.Construction.native
#print axioms Airbender.Blake2G.Construction.native_family
#print axioms Airbender.Blake2G.Construction.Witness.native_row
#print axioms Airbender.Blake2Round.Construction.holds
#print axioms Airbender.Blake2Round.Construction.native
#print axioms Airbender.Blake2Round.Construction.native_family
#print axioms Airbender.Blake2Round.Construction.Witness.native_row

#print axioms Airbender.Trace.Construction.UnifiedBoundary.complete
#print axioms Airbender.Trace.Construction.UnifiedBoundary.native_of_path
#print axioms Airbender.Trace.Construction.UnifiedBoundary.boot
#print axioms Airbender.Trace.Construction.UnifiedBoundary.arguments
#print axioms Airbender.Trace.Construction.UnifiedBoundary.teardown_image
#print axioms Airbender.Trace.Construction.UnifiedBoundary.terminal_image
#print axioms Airbender.Trace.Construction.UnifiedBoundary.cells_distinct
#print axioms Airbender.Trace.Construction.UnifiedBoundary.cells_aligned
#print axioms Airbender.Trace.Construction.UnifiedBoundary.ram_mem
#print axioms Airbender.Trace.Construction.UnifiedPublicSetup.bound
#print axioms Airbender.Trace.Construction.FieldRow.build_path_with_pcs
#print axioms Airbender.Trace.Construction.FieldRow.Path.program_noSpecial5
#print axioms Airbender.Trace.Construction.UnifiedBoundary.Witness.complete

#print axioms Airbender.Trace.Construction.FieldRow.build_path
#print axioms Airbender.Trace.Construction.FieldRow.Path.states
#print axioms Airbender.Trace.Construction.FieldRow.Path.memory
#print axioms Airbender.Trace.Construction.FieldRow.Path.stream
#print axioms Airbender.Trace.Construction.FieldRow.Path.input_drop
#print axioms Airbender.Trace.Construction.FieldRow.Path.native_rows
#print axioms Airbender.Trace.Construction.FieldRow.Certificate.native
#print axioms Airbender.UnifiedReduced.Modular.FrameConstruction.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Nop.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Arithmetic.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Binary.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Rotate.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Shift.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Comparison.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Control.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.buildFieldRow
#print axioms Airbender.UnifiedReduced.Standard.Construction.CSR.buildFieldRow

#print axioms ExplicitCircuit.from_bind
#print axioms ExplicitCircuit.from_map
#print axioms GeneralFormalCircuit.toWithHint
#print axioms Circuit.instLawfulMonad
#print axioms Vector.toList_mapM
#print axioms Circuit.ConstantLength.fromConstantLength'
#print axioms ExplicitCircuit.from_forEach
#print axioms ExplicitCircuit.from_map_loop
#print axioms ExplicitCircuit.from_mapFinRange
#print axioms ExplicitCircuit.from_foldl
#print axioms ExplicitCircuit.from_foldlRange
#print axioms Gadgets.Equality.circuit
#print axioms U64.AssertNormalized.circuit
#print axioms Airbender.Specs.Keccak256.keccakRound
#print axioms Airbender.Specs.Keccak256.keccakPermutation

#print axioms Airbender.Keccak.constraint_count
#print axioms Airbender.Keccak.lookup_count
#print axioms Airbender.Keccak.port_layout
#print axioms Airbender.Keccak.Proofs.control_bits
#print axioms Airbender.Keccak.Proofs.control_high_zero
#print axioms Airbender.Keccak.Proofs.selector_counts
#print axioms Airbender.Keccak.Proofs.control_read_bound
#print axioms Airbender.Keccak.Proofs.operation_tags_bounded
#print axioms Airbender.Keccak.Proofs.tag_polynomial
#print axioms Airbender.Keccak.Proofs.selected_modes
#print axioms Airbender.Keccak.Proofs.selected_tags
#print axioms Airbender.Keccak.Proofs.inactive_tags
#print axioms Airbender.Keccak.Proofs.xor_lookup
#print axioms Airbender.Keccak.Proofs.byte_query_arity
#print axioms Airbender.Keccak.Proofs.byte_query_shape
#print axioms Airbender.Keccak.Proofs.theta_byte_relations
#print axioms Airbender.Keccak.Proofs.pointer_alignment
#print axioms Tests.Keccak.inactiveSatisfies
#print axioms Tests.Keccak.inactiveZeroTags
#print axioms Tests.Keccak.xorBoundaryAccepted
#print axioms Tests.Keccak.wrongXorRejected
#print axioms Tests.Keccak.oversizedXorOperandRejected
#print axioms Airbender.Arithmetic.value_of_bounded_pair
#print axioms Airbender.Arithmetic.xor_of_four_chunks
#print axioms Airbender.Keccak.Proofs.theta_limb_xors
#print axioms Airbender.Keccak.Proofs.theta_lane_xor
#print axioms Airbender.Keccak.Proofs.theta_scratch_preserved
#print axioms Airbender.Arithmetic.and_of_chunks
#print axioms Airbender.Arithmetic.and_of_four_chunks
#print axioms Airbender.Arithmetic.andn_of_chunks
#print axioms Airbender.Arithmetic.andn_of_four_limbs
#print axioms Airbender.Keccak.Proofs.chi_first
#print axioms Airbender.Keccak.Proofs.chi_second
#print axioms Airbender.Keccak.Proofs.round_bound
#print axioms Airbender.Keccak.Proofs.decoded_control
#print axioms Airbender.Keccak.iotaState
#print axioms Airbender.Keccak.IotaMapping
#print axioms Airbender.Keccak.IotaResult
#print axioms Airbender.Keccak.Proofs.iota_column
#print axioms Airbender.Arithmetic.rotate_left_one_of_limbs
#print axioms Airbender.Keccak.readLaneLimbs
#print axioms Airbender.Keccak.writeLaneLimbs
#print axioms Airbender.Keccak.MixMapping
#print axioms Airbender.Keccak.MixResult
#print axioms Airbender.Keccak.Proofs.Mix.mix_routes
#print axioms Airbender.Keccak.Proofs.Mix.mix_xor_limb
#print axioms Airbender.Keccak.Proofs.Mix.mix_xor_operation
#print axioms Airbender.Keccak.Proofs.Mix.mix_rotation_parts
#print axioms Airbender.Keccak.Proofs.Mix.mix_rotated_limb
#print axioms Airbender.Keccak.Proofs.Mix.mix_rotation_operation
#print axioms Airbender.Keccak.Proofs.mix_preserved
#print axioms Airbender.Keccak.Proofs.Mix.stage_writes
#print axioms Airbender.Arithmetic.rotated_lane_limb_bound
#print axioms Airbender.Arithmetic.rotate_left_of_limbs
#print axioms Airbender.Keccak.Proofs.lane_of_limbs
#print axioms Airbender.Keccak.rhoDestinations
#print axioms Airbender.Keccak.ThetaRhoMapping
#print axioms Airbender.Keccak.RhoResult
#print axioms Airbender.Keccak.Proofs.Rho.rho_routes
#print axioms Airbender.Keccak.Proofs.Rho.rho_rotation_parts
#print axioms Airbender.Keccak.Proofs.Rho.rho_rotated_limb
#print axioms Airbender.Keccak.Proofs.Rho.rho_rotated_lane
#print axioms Tests.KeccakTheta.nativeLaneValues
#print axioms Tests.KeccakTheta.wrongWriteRejected
#print axioms Airbender.Verification.IndirectPort.scaled_address
#print axioms Airbender.Keccak.Proofs.controller_lookup
#print axioms Airbender.Keccak.Proofs.controller_columns
#print axioms Airbender.Keccak.Proofs.controller_indices
#print axioms Airbender.Keccak.Proofs.addresses
#print axioms Tests.KeccakTheta.boundaryNoCarry
#print axioms Airbender.Keccak.Proofs.fixed_lookup
#print axioms Airbender.Keccak.Proofs.byte_lookup_checks
#print axioms Tests.KeccakFixedTables.iotaInitialAccepted
#print axioms Tests.KeccakFixedTables.iotaFinalByteAccepted
#print axioms Tests.KeccakFixedTables.andnAccepted
#print axioms Tests.KeccakFixedTables.maximumRotationAccepted
#print axioms Tests.KeccakFixedTables.zeroRotationAccepted
#print axioms Tests.KeccakFixedTables.wrongIotaRejected
#print axioms Tests.KeccakFixedTables.wrongAndnRejected
#print axioms Tests.KeccakFixedTables.wrongRotationRejected
#print axioms Tests.KeccakFixedTables.oversizedRotationRejected
#print axioms Tests.KeccakFixedTables.nonzeroPaddingRejected
#print axioms Airbender.Arithmetic.field_selection
#print axioms Airbender.Keccak.Proofs.control_update_checks
#print axioms Tests.KeccakControlUpdate.thetaRolloverSatisfies
#print axioms Tests.KeccakControlUpdate.chiRolloverSatisfies
#print axioms Tests.KeccakControlUpdate.inactivePreservesSatisfies
#print axioms Tests.KeccakControlUpdate.nativeRolloverValues

#print axioms Airbender.Verification.holds_of_sublist
#print axioms Airbender.Verification.holds_append
#print axioms Airbender.Blake2G.Proofs.mixing_constraint_count
#print axioms Airbender.Blake2G.Proofs.mixing_lookup_count
#print axioms Airbender.Blake2G.Proofs.mixing_holds
#print axioms Airbender.Blake2G.Proofs.mixing_flags
#print axioms Airbender.Blake2G.Proofs.mixing_soundness
#print axioms Tests.Blake2G.wrongMixingOutputRejected
#print axioms Airbender.Blake2G.Proofs.serialized_field
#print axioms Airbender.Blake2G.Proofs.mixing_output_bounds
#print axioms Airbender.Blake2G.State.Proofs.reference_update
#print axioms Airbender.Blake2Round.Preparation.Proofs.splitWord_bounded
#print axioms Airbender.Blake2Round.Preparation.Proofs.set_bounded
#print axioms Airbender.Blake2Round.Preparation.Proofs.append_bounded
#print axioms Airbender.Blake2Round.Preparation.Proofs.iv_bounded
#print axioms Airbender.Blake2Round.Preparation.Proofs.configuredIV_bounded
#print axioms Airbender.Blake2Round.Preparation.Proofs.compressionIV_bounded
#print axioms Airbender.Blake2Round.Preparation.Proofs.output_bounded
#print axioms Airbender.Blake2Round.Row.Proofs.soundness
#print axioms Airbender.Arithmetic.bounded_carry_step
#print axioms Airbender.Arithmetic.subtraction_zero
#print axioms Airbender.Bigint.Equality.Proofs.native_steps
#print axioms Airbender.Bigint.Equality.Proofs.native_results
#print axioms Airbender.Bigint.Equality.Proofs.native_sum
#print axioms Airbender.Bigint.Equality.Proofs.native_zero_check
#print axioms Airbender.Bigint.Equality.Proofs.native_control
#print axioms Airbender.Bigint.Equality.Proofs.carry_bounded
#print axioms Airbender.Bigint.Equality.Proofs.result_ranges
#print axioms Airbender.Bigint.Equality.Proofs.natural_steps
#print axioms Airbender.Bigint.Equality.Proofs.sum_zero_iff
#print axioms Airbender.Bigint.Equality.Proofs.soundness
#print axioms Tests.Bigint.Equality.equalSatisfies
#print axioms Airbender.Verification.pair_value_of_row
#print axioms Airbender.Bigint.Proofs.low_byte_value
#print axioms Airbender.Bigint.Proofs.fixed_row_values
#print axioms Airbender.Bigint.Multiplication.Proofs.range_values
#print axioms Airbender.Bigint.Multiplication.Proofs.source_low_bytes
#print axioms Airbender.Bigint.Multiplication.Proofs.limb_bytes
#print axioms Airbender.Bigint.Multiplication.Proofs.carry_ranges
#print axioms Airbender.Bigint.Multiplication.Proofs.carry_bounded
#print axioms Airbender.Bigint.Multiplication.Proofs.merged_product
#print axioms Airbender.Bigint.Multiplication.Proofs.product_ranges
#print axioms Tests.BigintMultiplication.incorrectLowByteRejected
#print axioms Tests.BigintMultiplication.oversizedCarryRejected
#print axioms Tests.BigintMultiplication.pairedCarryRejected
#print axioms Tests.BigintMultiplication.lowProductOverflowRejected
#print axioms Tests.BigintMultiplication.maximalLimbBytes
#print axioms Airbender.Bigint.Proofs.source_ranges
#print axioms Airbender.Bigint.Proofs.mapped_source_ranges
#print axioms Airbender.Bigint.Additive.Proofs.modeled_soundness
#print axioms Airbender.Bigint.Equality.Proofs.modeled_soundness
#print axioms Tests.Bigint.Additive.sourceOverflowRejected
#print axioms Airbender.Arithmetic.carry_chain
#print axioms Airbender.Bigint.Additive.Proofs.selected_operations
#print axioms Airbender.Bigint.Additive.Proofs.carry_bits
#print axioms Airbender.Bigint.Additive.Proofs.result_ranges
#print axioms Airbender.Bigint.Additive.Proofs.native_steps
#print axioms Airbender.Bigint.Additive.Proofs.native_results
#print axioms Airbender.Bigint.Additive.Proofs.returned_control
#print axioms Airbender.Bigint.Additive.Proofs.value_limbSum
#print axioms Airbender.Bigint.Additive.Proofs.natural_steps
#print axioms Airbender.Bigint.Additive.Proofs.soundness
#print axioms Tests.Bigint.Additive.zeroAddSatisfies
#print axioms Airbender.Bigint.constraint_count
#print axioms Airbender.Bigint.lookup_count
#print axioms Airbender.Bigint.Control.Proofs.control_bits
#print axioms Airbender.Bigint.Control.Proofs.opcode_exclusivity
#print axioms Airbender.Bigint.Control.Proofs.mask_bounded
#print axioms Airbender.Bigint.Control.Proofs.soundness
#print axioms Airbender.Blake2Round.Proofs.call_reference
#print axioms Airbender.Blake2Round.Proofs.input_after_update
#print axioms Airbender.Blake2Round.Proofs.phase_reference
#print axioms Airbender.Blake2Round.Proofs.round_phases
#print axioms Airbender.Blake2Round.Proofs.diagonal_facts
#print axioms Airbender.Blake2Round.Proofs.diagonal_g_input_bounds
#print axioms Airbender.Blake2Round.Proofs.diagonal_g_soundness
#print axioms Airbender.Blake2Round.Proofs.diagonal_g_output_bounds
#print axioms Airbender.Blake2Round.Proofs.extended_writes
#print axioms Airbender.Blake2Round.Proofs.extended_words_bounded
#print axioms Airbender.Blake2Round.Proofs.GTrace.sound
#print axioms Airbender.Blake2Round.Proofs.mixing_soundness
#print axioms Tests.Blake2Round.wrongDiagonalCarryRejected
#print axioms Airbender.Blake2Round.Proofs.finalization_flag
#print axioms Airbender.Blake2Round.Proofs.chaining_preserved
#print axioms Tests.Blake2Round.wrongFinalFlagRejected
#print axioms Airbender.Arithmetic.value_of_chunks
#print axioms Airbender.Blake2Round.Proofs.xor_limb_chunks
#print axioms Airbender.Blake2Round.Proofs.final_query
#print axioms Airbender.Blake2Round.Proofs.final_write
#print axioms Airbender.Blake2Round.Proofs.ac_limb_xor
#print axioms Airbender.Blake2Round.Proofs.bd_limb_xor
#print axioms Airbender.Blake2Round.Proofs.final_limb_xor
#print axioms Airbender.Blake2Round.Proofs.xor_three_words
#print axioms Airbender.Blake2Round.Proofs.final_xor_writes
#print axioms Airbender.Blake2Round.Proofs.finalization_soundness
#print axioms Tests.Blake2Round.wrongFinalChunkRejected
#print axioms Airbender.Verification.block_offset_bound
#print axioms Airbender.Verification.IndirectPort.constant_address
#print axioms Airbender.Blake2Round.state_port_layout
#print axioms Airbender.Blake2Round.message_port_layout
#print axioms Airbender.Blake2Round.Addresses.Proofs.soundness
#print axioms Tests.Blake2Round.lastStateAddress
#print axioms Tests.Blake2Round.lastMessageAddress
#print axioms Airbender.Blake2Round.Proofs.column_facts
#print axioms Airbender.Blake2Round.Proofs.column_g_soundness
#print axioms Airbender.Blake2Round.Proofs.column_g_output_bounds
#print axioms Tests.Blake2Round.wrongColumnCarryRejected

#print axioms Airbender.Blake2Round.constraint_count
#print axioms Airbender.Blake2Round.lookup_count
#print axioms Airbender.Blake2Round.Control.Proofs.control_bits
#print axioms Airbender.Blake2Round.Control.Proofs.soundness
#print axioms Airbender.Blake2Round.Proofs.lookup_facts_raw
#print axioms Airbender.Blake2Round.SetupProofs.setupRow_eq
#print axioms Airbender.Blake2Round.Proofs.data_lookups
#print axioms Airbender.Arithmetic.value_of_scaled_range
#print axioms Airbender.Blake2Round.Proofs.pointer_alignment
#print axioms Tests.Blake2Round.wrongFirstXorRejected
#print axioms Airbender.Blake2Round.Preparation.Proofs.chaining
#print axioms Airbender.Blake2Round.Preparation.Proofs.extended
#print axioms Airbender.Blake2Round.Preparation.Proofs.message
#print axioms Airbender.Blake2Round.Preparation.Proofs.soundness
#print axioms Airbender.Delegation.Proofs.path_word_sequence
#print axioms Airbender.Blake2Round.Proofs.exclusive_mask
#print axioms Airbender.Blake2Round.Proofs.control_flags
#print axioms Airbender.Arithmetic.Word.eq_of_value
#print axioms Airbender.Delegation.Proofs.reverse_fold
#print axioms Airbender.Delegation.Proofs.reverse_constant
#print axioms Airbender.Blake2Round.Proofs.row_compression
#print axioms Tests.Blake2Compression.empty_block_digest
#print axioms Airbender.Keccak.Proofs.rho_preserved
#print axioms Airbender.Keccak.Proofs.lane_half_address_injective
#print axioms Airbender.Keccak.Proofs.row_micro_writes
#print axioms Airbender.Keccak.Proofs.micro_value_eq
#print axioms Airbender.Keccak.Proofs.micro_step_get
#print axioms Airbender.Delegation.Proofs.interval_fold
#print axioms Tests.Blake2RoundCall.full_round_controls
#print axioms Tests.Blake2RoundCall.reduced_round_controls
#print axioms Tests.Blake2RoundCall.another_round_rejected
#print axioms Tests.Blake2RoundCall.changed_request_flags_rejected
#print axioms Airbender.Blake2Round.Schedule.Proofs.equations
#print axioms Airbender.Blake2Round.Schedule.Proofs.soundness

#print axioms Airbender.Blake2G.Control.Proofs.state_offsets_bounded
#print axioms Airbender.Blake2G.Control.Proofs.message_offsets_bounded

#print axioms Airbender.Blake2G.Control.Proofs.active_state_distinct
#print axioms Airbender.Blake2G.State.Proofs.reference_selected
#print axioms Airbender.Blake2G.State.Proofs.reference_untouched
#print axioms Airbender.Blake2G.State.Proofs.selected_distinct
#print axioms Tests.Blake2G.aliasedStateLanesRejected

#print axioms Airbender.Blake2G.indirect_port_layout
#print axioms Airbender.Verification.block64_offset_bound
#print axioms Airbender.Verification.IndirectPort.word_address
#print axioms Tests.Blake2G.lastLaneAddress

#print axioms Airbender.Blake2G.Proofs.control_lookup
#print axioms Airbender.Blake2G.Control.Proofs.controller_bounded
#print axioms Airbender.Blake2G.Control.Proofs.controller_lanes
#print axioms Airbender.Blake2G.Control.Proofs.controller_input
#print axioms Airbender.Blake2G.Control.Proofs.control_columns
#print axioms Tests.Blake2G.wrongControlWriteRejected

#print axioms Airbender.PCState.Proofs.encoded_bounds
#print axioms Airbender.PCState.Proofs.decoder_high_bound
#print axioms Airbender.PCState.outgoing_bounds

#print axioms Airbender.Blake2G.Proofs.control_high_zero
#print axioms Airbender.Blake2G.Proofs.pointer_alignment
#print axioms Airbender.Specs.BLAKE3.g
#print axioms Airbender.Arithmetic.xor_of_chunks
#print axioms Airbender.Arithmetic.rotate_right_of_chunks
#print axioms Airbender.Blake2G.Proofs.xor_lookup
#print axioms Airbender.Blake2G.Proofs.data_lookups
#print axioms Airbender.Arithmetic.value_of_scaled_chunks
#print axioms Airbender.Arithmetic.Word.add32_of_limbs
#print axioms Airbender.Blake2G.Proofs.first_byte_splits
#print axioms Airbender.Blake2G.Proofs.first_rotation
#print axioms Airbender.Blake2G.Proofs.first_addition
#print axioms Airbender.Arithmetic.value_of_three_chunks
#print axioms Airbender.Blake2G.Proofs.first_middle_splits
#print axioms Airbender.Blake2G.Proofs.first_rotation12
#print axioms Airbender.Blake2G.Proofs.first_c_addition
#print axioms Airbender.Blake2G.Proofs.inverse256
#print axioms Airbender.Blake2G.Proofs.second_byte_splits
#print axioms Airbender.Blake2G.Proofs.second_rotation
#print axioms Airbender.Blake2G.Proofs.second_addition
#print axioms Airbender.Blake2G.Proofs.second_c_splits
#print axioms Airbender.Blake2G.Proofs.second_rotation7
#print axioms Airbender.Blake2G.Proofs.second_c_addition
#print axioms Airbender.Blake2G.Proofs.mixing_outputs
#print axioms Airbender.Blake2G.Proofs.reference_components
#print axioms Airbender.Blake2G.soundness

#print axioms SailRV32.Functions.execute_LOAD
#print axioms SailRV32.Functions.execute_STORE
#print axioms _root_.plat_term_write
#print axioms _root_.load_reservation
#print axioms _root_.match_reservation

#print axioms Airbender.AddSub.Proofs.pc_successor
#print axioms Airbender.AddSub.Proofs.local_flags
#print axioms Airbender.AddSub.Proofs.delegation_zeroes
#print axioms Airbender.AddSub.Proofs.timestamp_equations
#print axioms Tests.NonDeterminism.read_constraints
#print axioms Airbender.Verification.assertion_of_holds
#print axioms Airbender.Verification.lookup_of_holds
#print axioms Airbender.Verification.range16Table
#print axioms Airbender.Verification.range16_bound

#print axioms Airbender.JumpBranchSlt.Proofs.local_flags
#print axioms Airbender.JumpBranchSlt.Proofs.local_ranges
#print axioms Airbender.JumpBranchSlt.Proofs.timestamp_equations
#print axioms Airbender.JumpBranchSlt.Proofs.unsigned_borrow
#print axioms Airbender.JumpBranchSlt.Proofs.unsigned_destination
#print axioms Airbender.JumpBranchSlt.Proofs.lookup_values
#print axioms Airbender.Verification.regIsZero_value
#print axioms Airbender.Verification.u16Sign_value
#print axioms Airbender.Verification.conditional_value
#print axioms Airbender.Verification.jumpCleanup_value
#print axioms Airbender.Arithmetic.Word.borrow_iff

#print axioms Airbender.JumpBranchSlt.Proofs.signed_destination
#print axioms Airbender.JumpBranchSlt.Proofs.branch_resolution
#print axioms Airbender.JumpBranchSlt.Proofs.branch_pc
#print axioms SailRV32.Functions.execute_BTYPE
#print axioms SailRV32.Functions.execute_JAL
#print axioms SailRV32.Functions.execute_JALR
#print axioms _root_.sys_enable_experimental_extensions
#print axioms Airbender.JumpBranchSlt.Proofs.masked_destination
#print axioms Airbender.JumpBranchSlt.Proofs.subtraction_equations
#print axioms Airbender.JumpBranchSlt.Proofs.pc_carries
#print axioms Airbender.JumpBranchSlt.Proofs.resolution_key
#print axioms Airbender.Arithmetic.Word.signed_lt_iff

#print axioms Airbender.JumpBranchSlt.Proofs.jump_link
#print axioms Airbender.JumpBranchSlt.Proofs.jump_pc
#print axioms Airbender.JumpBranchSlt.Proofs.arithmetic_carries
#print axioms Airbender.Arithmetic.clear_low_bit_toNat

#print axioms Airbender.MulDiv.Proofs.local_flags
#print axioms Airbender.MulDiv.Proofs.local_ranges
#print axioms Airbender.MulDiv.Proofs.byte_values
#print axioms Airbender.MulDiv.Proofs.carry_bounds
#print axioms Airbender.MulDiv.Proofs.divisor_zero_iff
#print axioms Airbender.MulDiv.Proofs.division_by_zero
#print axioms Airbender.MulDiv.Proofs.pc_successor
#print axioms Airbender.Verification.u16LowByte_value
#print axioms Airbender.Verification.range13_bound
#print axioms Airbender.Arithmetic.product_of_columns
#print axioms Airbender.MulDiv.Proofs.product_with_remainder

#print axioms Airbender.MulDiv.Proofs.remainder_lt_divisor
#print axioms Airbender.MulDiv.Proofs.division_nonzero
#print axioms Airbender.MulDiv.Proofs.multiplication_result
#print axioms Airbender.ShiftBinop.Proofs.local_flags
#print axioms Airbender.ShiftBinop.Proofs.local_ranges
#print axioms Airbender.ShiftBinop.Proofs.pc_successor
#print axioms Airbender.Verification.binary_lookup
#print axioms Airbender.Arithmetic.bytes_value

#print axioms Airbender.Arithmetic.or_eq_add_of_disjoint
#print axioms Airbender.Arithmetic.chunks_disjoint
#print axioms Airbender.Arithmetic.chunks_or
#print axioms Airbender.Arithmetic.mapped_chunks_value
#print axioms Airbender.Verification.tagged_lookup_row
#print axioms Airbender.Verification.truncation_lookup
#print axioms Airbender.Verification.shift_lookup
#print axioms Airbender.Verification.shift_contributions_value
#print axioms Airbender.Verification.low_byte_shift_amount
#print axioms Airbender.ShiftBinop.Proofs.shift_amount
#print axioms Airbender.ShiftBinop.Proofs.shift_bytes
#print axioms Airbender.ShiftBinop.Proofs.shift_destination
#print axioms SailRV32.Functions.execute_SHIFTIOP

#print axioms SailRV32.Functions.execute_RTYPE
#print axioms SailRV32.Functions.execute_ITYPE

#print axioms Airbender.Verification.rev8_bytes
#print axioms Airbender.Verification.rev8_value
#print axioms Airbender.Reference.Sail.rev8_eq
#print axioms SailRV32.Functions.execute_REV8

#print axioms Airbender.WordMemory.Proofs.local_flags
#print axioms Airbender.WordMemory.Proofs.local_ranges
#print axioms Airbender.WordMemory.Proofs.pc_successor
#print axioms Airbender.WordMemory.Proofs.effective_address
#print axioms Airbender.WordMemory.Proofs.register_address
#print axioms Airbender.WordMemory.Proofs.rom_selection
#print axioms Airbender.WordMemory.Proofs.data_lookup
#print axioms Airbender.WordMemory.Proofs.ram_data
#print axioms Airbender.WordMemory.Proofs.rom_data

#print axioms Airbender.SubwordMemory.Proofs.local_flags
#print axioms Airbender.SubwordMemory.Proofs.local_ranges
#print axioms Airbender.SubwordMemory.Proofs.pc_successor
#print axioms Airbender.SubwordMemory.Proofs.register_address
#print axioms Airbender.SubwordMemory.Proofs.aligned_address
#print axioms Airbender.SubwordMemory.Proofs.halfword_aligned
#print axioms Airbender.SubwordMemory.Proofs.effective_address
#print axioms Airbender.SubwordMemory.Proofs.rom_selection
#print axioms Airbender.SubwordMemory.Proofs.clearing_query
#print axioms Airbender.SubwordMemory.Proofs.data_query
#print axioms Airbender.SubwordMemory.Proofs.ram_load_query
#print axioms Airbender.SubwordMemory.Proofs.rom_load_query
#print axioms Airbender.SubwordMemory.Proofs.store_query
#print axioms Airbender.Arithmetic.range_separator

#print axioms Airbender.Verification.subwordRow
#print axioms Airbender.Verification.subwordTable
#print axioms Airbender.Verification.subword_ram_values
#print axioms Airbender.Verification.subword_ram_bounds
#print axioms Airbender.SubwordMemory.Proofs.ram_output_bounds
#print axioms Airbender.Verification.subword_extract
#print axioms Airbender.Verification.subwordStoreContribution
#print axioms Airbender.Verification.subword_store_values
#print axioms Airbender.Verification.subword_zero_values
#print axioms Airbender.Verification.subword_store_entry
#print axioms Airbender.Verification.subword_store_packed
#print axioms Airbender.SubwordMemory.Proofs.clearing_data
#print axioms Airbender.SubwordMemory.Proofs.store_contribution
#print axioms Airbender.SubwordMemory.Proofs.store_data

#print axioms Airbender.SubwordMemory.Proofs.store_byte_encoding

#print axioms Airbender.Arithmetic.boolean_sum_le_one
#print axioms Airbender.UnifiedReduced.Proofs.local_flags
#print axioms Airbender.UnifiedReduced.Proofs.dispatch_count
#print axioms Airbender.UnifiedReduced.Proofs.pc_bounds
#print axioms Airbender.UnifiedReduced.Proofs.pc_successor
#print axioms Airbender.Arithmetic.sum_le_one_exclusive
#print axioms Airbender.UnifiedReduced.Proofs.dispatch_exclusive
#print axioms Airbender.UnifiedReduced.Proofs.initial_pc_hi_bound
#print axioms Airbender.Arithmetic.Word.add_of_limbs
#print axioms Airbender.UnifiedReduced.Proofs.destination_bounds

#print axioms Airbender.UnifiedReduced.clockConstraints
#print axioms Airbender.UnifiedReduced.memory_clocks
#print axioms Airbender.Trace.UnifiedTrace
#print axioms Airbender.UnifiedReduced.Proofs.timestamp_equations
#print axioms Airbender.UnifiedReduced.Proofs.final_clock_bound
#print axioms Airbender.UnifiedReduced.Proofs.clock_advance
#print axioms Airbender.UnifiedReduced.Proofs.clocks
#print axioms Airbender.UnifiedReduced.Proofs.unifiedClockLaws
#print axioms Airbender.UnifiedReduced.Proofs.row_write_sources

#print axioms Airbender.Arithmetic.byte_product
#print axioms Airbender.Arithmetic.byte_product_bounds
#print axioms Airbender.Arithmetic.diagonal_bound
#print axioms Airbender.Arithmetic.multiplication_column_bound
#print axioms Airbender.Arithmetic.weighted_diagonal
#print axioms Airbender.Arithmetic.multiplication_columns
#print axioms Airbender.Arithmetic.limb_sum_bound
#print axioms Airbender.Arithmetic.weighted_limb_bound
#print axioms Airbender.Arithmetic.weighted_sum_zero
#print axioms Airbender.Arithmetic.field_sum_zero
#print axioms Airbender.Arithmetic.product_halves
#print axioms Airbender.Bigint.Multiplication.Proofs.native_columns
#print axioms Airbender.Bigint.Multiplication.Proofs.incoming_value
#print axioms Airbender.Bigint.Multiplication.Proofs.outgoing_value
#print axioms Airbender.Bigint.Multiplication.Proofs.carry_value_bound
#print axioms Airbender.Bigint.Multiplication.Proofs.natural_columns
#print axioms Airbender.Bigint.Multiplication.Proofs.full_product
#print axioms Airbender.Bigint.Multiplication.Proofs.native_writes
#print axioms Airbender.Bigint.Multiplication.Proofs.native_high_sum
#print axioms Airbender.Bigint.Multiplication.Proofs.native_control
#print axioms Airbender.Bigint.Multiplication.Proofs.half_ranges
#print axioms Airbender.Bigint.Multiplication.Proofs.half_bounds
#print axioms Airbender.Bigint.Multiplication.Proofs.product_split
#print axioms Airbender.Bigint.Multiplication.Proofs.high_zero
#print axioms Airbender.Bigint.Multiplication.Proofs.soundness
#print axioms Tests.BigintMultiplication.missingOverflowRejected

#print axioms Airbender.Bigint.Addresses.port_layout
#print axioms Airbender.Bigint.Addresses.Proofs.pointer_alignment
#print axioms Airbender.Bigint.Addresses.Proofs.soundness
#print axioms Tests.BigintAddresses.unalignedPointerRejected
#print axioms Tests.BigintAddresses.boundaryAddresses

#print axioms Tests.BigintAbi.noOpcodeSatisfies
#print axioms Tests.BigintAbi.activeWithoutOpcode
#print axioms Tests.BigintAbi.validOpcodeHighAccepted

#print axioms Airbender.Trace.Proofs.unpack_decoder_bits_general

#print axioms Airbender.Bigint.timestamp_count
#print axioms Airbender.Bigint.delegation_columns
#print axioms Airbender.Bigint.memory_clocks
#print axioms Airbender.Bigint.Proofs.clock_facts
#print axioms Airbender.Blake2G.timestamp_count
#print axioms Airbender.Blake2G.delegation_columns
#print axioms Airbender.Blake2G.memory_clocks
#print axioms Airbender.Blake2G.Proofs.clock_facts
#print axioms Airbender.Blake2Round.timestamp_count
#print axioms Airbender.Blake2Round.delegation_columns
#print axioms Airbender.Blake2Round.memory_clocks
#print axioms Airbender.Blake2Round.Proofs.clock_facts
#print axioms Airbender.Keccak.timestamp_count
#print axioms Airbender.Keccak.delegation_columns
#print axioms Airbender.Keccak.memory_clocks
#print axioms Airbender.Keccak.Proofs.clock_facts
#print axioms Airbender.Trace.Proofs.keyed_origins
#print axioms Airbender.Trace.Proofs.cell_history_of_path
#print axioms Airbender.Delegation.Proofs.row_facts
#print axioms Airbender.Delegation.Proofs.ports_clocks
#print axioms Airbender.Delegation.Proofs.preserved_addresses
#print axioms Tests.DelegationTimestamps.nativeQueries
#print axioms Tests.DelegationTimestamps.nonadvancingAccessRejected
#print axioms Tests.DelegationTimestamps.invalidInvocationRejected

#print axioms Airbender.Blake2G.Proofs.memory_write_rule
#print axioms Airbender.Blake2G.Proofs.memory_rules

#print axioms Airbender.Blake2Round.Proofs.extended_write_bounds
#print axioms Airbender.Blake2Round.Proofs.state_write_bounds
#print axioms Airbender.Blake2Round.Proofs.final_flag_boolean
#print axioms Airbender.Blake2Round.Proofs.memory_write_rule
#print axioms Airbender.Blake2Round.Proofs.memory_rules

#print axioms Airbender.UnifiedReduced.Proofs.zero_operands_result
#print axioms Airbender.Bigint.Proofs.written_limb_bounds
#print axioms Airbender.Bigint.Proofs.returned_control_bounds
#print axioms Airbender.Bigint.Proofs.memory_write_rule
#print axioms Airbender.Bigint.Proofs.memory_rules

#print axioms Airbender.Keccak.Proofs.iota_written_bounds
#print axioms Airbender.Keccak.Proofs.mix_written_bounds
#print axioms Airbender.Keccak.Proofs.theta_written_bounds
#print axioms Airbender.Keccak.Proofs.rho_written_bounds
#print axioms Airbender.Keccak.Proofs.chi_written_bounds
#print axioms Airbender.Keccak.Proofs.written_limb_bounds
#print axioms Airbender.Keccak.Proofs.returned_control_bounds
#print axioms Airbender.Keccak.Proofs.memory_write_rule

#print axioms Airbender.Trace.Proofs.last_write_relabel
#print axioms Airbender.Trace.Proofs.consistent_relabel
#print axioms Airbender.Trace.Proofs.split_memory_history
#print axioms Airbender.Delegation.Proofs.port_not_zero

#print axioms Airbender.UnifiedReduced.Proofs.word_memory_address
#print axioms Airbender.UnifiedReduced.Proofs.word_memory_copy

#print axioms Airbender.Bigint.Native.Proofs.native_word_roles
#print axioms Airbender.Bigint.Native.Proofs.arithmetic_effects

#print axioms Airbender.Blake2G.Native.Proofs.native_mapping
#print axioms Airbender.Blake2Round.Native.Proofs.native_mapping

#print axioms Airbender.Verification.binary_row_shape
#print axioms Airbender.Arithmetic.byte_pair_value
#print axioms Airbender.Arithmetic.Word.byte_fields

#print axioms Airbender.Keccak.Controller.Proofs.physical_bound
#print axioms Airbender.Keccak.Controller.Proofs.physical_injective
#print axioms Airbender.Keccak.Controller.Proofs.rows_bound
#print axioms Airbender.Keccak.Native.Proofs.lane_ports
#print axioms Tests.KeccakController.initial_iota
#print axioms Tests.KeccakController.theta_physical_slots
#print axioms Tests.KeccakController.last_chi_slots
#print axioms Tests.KeccakController.round24_layout
#print axioms Tests.KeccakController.invalid_round_fallback
#print axioms Tests.KeccakController.padding_is_separate

#print axioms Airbender.Verification.shift_assembly
#print axioms Airbender.Verification.sum_byte_pairs

#print axioms Airbender.UnifiedReduced.Proofs.word_rom_selection

#print axioms Airbender.UnifiedReduced.Proofs.conditional_sign_key
#print axioms Airbender.UnifiedReduced.Proofs.control_assertions
#print axioms Airbender.UnifiedReduced.Control.Proofs.right_sign_source

#print axioms Airbender.Keccak.Proofs.control_packed_injective
#print axioms Airbender.Keccak.Proofs.schedule_start
#print axioms Airbender.Keccak.Proofs.schedule_finish
#print axioms Airbender.Keccak.Proofs.schedule_next
#print axioms Airbender.Keccak.Proofs.forced_schedule_step
#print axioms Airbender.Trace.Proofs.comparison_of_room
#print axioms Airbender.Trace.Proofs.native_port_order_of_room
#print axioms Airbender.Trace.Proofs.write_time_of_room
#print axioms Airbender.Delegation.Proofs.port_offset
#print axioms Tests.DelegationMemory.native_invocation_convention
#print axioms Airbender.Keccak.Proofs.deferred_iota_permutation
#print axioms Tests.KeccakSchedule.caller_endpoints
#print axioms Tests.KeccakSchedule.initial_parity
#print axioms Tests.KeccakSchedule.final_iota
#print axioms Tests.KeccakSchedule.final_transition

#print axioms Airbender.Delegation.Proofs.rows_from_path
#print axioms Tests.DelegationMemory.native_write_convention
#print axioms Tests.DelegationMemory.oracle_debug_assert_rejects_invocation

#print axioms Airbender.Delegation.Proofs.ordered_rows_from_path
#print axioms Airbender.Delegation.Proofs.group_call_events
#print axioms Airbender.Delegation.Proofs.call_group_perm
#print axioms Airbender.Keccak.Proofs.call_event_time
#print axioms Airbender.Blake2Round.Proofs.call_event_time

#print axioms Airbender.Delegation.Proofs.indexed_path_words
#print axioms Airbender.Blake2G.Proofs.forced_control_step
#print axioms Airbender.Blake2G.Proofs.call_event_time

#print axioms Airbender.Delegation.Proofs.indirect_cell
#print axioms Airbender.Keccak.Proofs.scheduled_lane_indices
#print axioms Airbender.Keccak.Proofs.scheduled_lane_coverage

#print axioms Airbender.Delegation.Requests.Proofs.caller_tokens
#print axioms Airbender.Delegation.Requests.Proofs.nonzero_matching
#print axioms Tests.DelegationZeroInvocation.active_zero_invocation_rejected
#print axioms Tests.DelegationZeroInvocation.inactive_zero_invocation_query
#print axioms Airbender.Blake2G.Proofs.word_port_address
#print axioms Airbender.Blake2G.Proofs.native_addresses

#print axioms Airbender.Keccak.Proofs.physical_cached
#print axioms Airbender.Keccak.Proofs.iota_phase_lanes
#print axioms Airbender.Keccak.Proofs.iota_phase_parities
#print axioms Airbender.Keccak.Proofs.mix_phase_frame
#print axioms Airbender.Keccak.Proofs.mix_phase_d
#print axioms Airbender.Keccak.Proofs.theta_phase_lanes
#print axioms Airbender.Keccak.Proofs.rho_phase_lanes
#print axioms Airbender.Keccak.Proofs.chi_phase_lanes
#print axioms Airbender.Keccak.Proofs.assembled_round_reference
#print axioms Airbender.Keccak.Proofs.final_iota_reference
#print axioms Airbender.Keccak.Proofs.final_layout
#print axioms Airbender.Keccak.Proofs.deferred_trace

#print axioms Airbender.Keccak.Split.ColumnParity.SetupProofs.setupRow_eq
#print axioms Airbender.Keccak.Split.ThetaRho.SetupProofs.setupRow_eq
#print axioms Airbender.Keccak.Split.Chi5.SetupProofs.setupRow_eq
#print axioms Airbender.Keccak.Split.Proofs.control_facts
#print axioms Airbender.Keccak.Split.Native.Proofs.row_facts

#print axioms Tests.DelegationCaller.satisfies
#print axioms Tests.DelegationCaller.request_address

#print axioms Airbender.Blake2G.Proofs.block_word_injective
#print axioms Airbender.Blake2G.Proofs.aligned_block_words_distinct

#print axioms Airbender.Trace.Proofs.state_clock_inputs
#print axioms Airbender.Delegation.Caller.Proofs.caller_clock
#print axioms Airbender.Delegation.Caller.Proofs.csr_injective

#print axioms Airbender.Delegation.Caller.WorkerEffect

#print axioms Airbender.Arithmetic.rotateRight_and
#print axioms Airbender.Arithmetic.rotateRight_or
#print axioms Airbender.Arithmetic.rotated_chunks_limb
#print axioms Airbender.Arithmetic.rotatedByte32
#print axioms Airbender.Arithmetic.rotated_chunk_pair
#print axioms Airbender.Arithmetic.sum_four
#print axioms Airbender.Arithmetic.rotated_limb_bytes

#print axioms Airbender.Trace.Proofs.Transfer.Data
#print axioms Airbender.Trace.Proofs.Transfer.Facts
#print axioms Airbender.Trace.Proofs.Transfer.rawEvents
#print axioms Airbender.Trace.Proofs.Transfer.memoryEpoch
#print axioms Airbender.Trace.Proofs.Transfer.eventClock
#print axioms Airbender.Trace.Proofs.Transfer.labeledEvents
#print axioms Airbender.Trace.Proofs.Transfer.seed_below_epoch
#print axioms Airbender.Trace.Proofs.Transfer.event_clock_order
#print axioms Airbender.Trace.Proofs.Transfer.zero_event_seed
#print axioms Airbender.Trace.Proofs.Transfer.raw_seed_bound
#print axioms Airbender.Trace.Proofs.Transfer.nativeEventClock
#print axioms Airbender.Trace.Proofs.Transfer.native_clock_roundtrip
#print axioms Airbender.Trace.Proofs.Transfer.labeled_events_split
#print axioms Airbender.Trace.Proofs.Transfer.produced_cell_values
#print axioms Airbender.Trace.Proofs.Transfer.read_cell_values
#print axioms Airbender.Delegation.Caller.architecturalPorts
#print axioms Airbender.Delegation.Caller.architecturalSteps
#print axioms Tests.DelegationSharedMemory.changed_source_locally_satisfies

#print axioms Airbender.Delegation.Proofs.operation_rules_of_queries
#print axioms Airbender.Blake2G.Native.Proofs.native_effects
#print axioms Airbender.Blake2Round.Native.Proofs.native_effects
#print axioms Airbender.Keccak.Native.Proofs.native_effects
#print axioms Airbender.Trace.Proofs.Transfer.WriteRules

#print axioms Airbender.Delegation.Caller.HashSpan
#print axioms Tests.DelegationOperationEffects.separate_empty_boundaries_rejected

#print axioms Airbender.Delegation.Caller.machinePorts
#print axioms Airbender.Delegation.Caller.Proofs.machine_port_native
#print axioms Airbender.Delegation.Caller.Proofs.worker_effects_of_reads
#print axioms Airbender.Trace.Proofs.Transfer.CellWriteRules
#print axioms Airbender.Trace.Proofs.Transfer.produced_cell_values_of_rules
#print axioms Airbender.Trace.Proofs.Transfer.read_cell_values_of_rules
#print axioms Tests.DelegationMixedMemory.fabricated_read_locally_satisfies

#print axioms Airbender.Trace.Proofs.state_path_checks
#print axioms Airbender.Trace.Proofs.state_clocks_unique

#print axioms Airbender.Delegation.Caller.startClock
#print axioms Airbender.Delegation.Caller.finishClock
#print axioms Airbender.Delegation.Caller.WorkerSlot

#print axioms Airbender.UnifiedReduced.Caller.request
#print axioms Airbender.UnifiedReduced.Caller.virtualPort
#print axioms Airbender.UnifiedReduced.Caller.sourceToken
#print axioms Airbender.UnifiedReduced.Caller.destinationToken
#print axioms Airbender.UnifiedReduced.Caller.initialPC
#print axioms Airbender.UnifiedReduced.Caller.finalPC
#print axioms Airbender.UnifiedReduced.Caller.Proofs.caller_zeroes

#print axioms Airbender.Delegation.Requests.Proofs.shifted_times_unique
#print axioms Airbender.Delegation.Requests.Proofs.bounded_pool
#print axioms Airbender.Delegation.Requests.Proofs.unique_fulfillment
#print axioms Airbender.Delegation.Caller.Proofs.worker_slot_of_clock
#print axioms Airbender.UnifiedReduced.Caller.Selected

#print axioms Airbender.UnifiedReduced.Caller.architecturalPorts
#print axioms Airbender.UnifiedReduced.Caller.machinePorts

#print axioms Tests.DelegationROMBoundary.worker_constraints
#print axioms Tests.DelegationROMBoundary.supported_copy_mode
#print axioms Tests.DelegationROMBoundary.worker_accesses_rom

#print axioms Airbender.Delegation.Proofs.split_clock

#print axioms Airbender.Trace.Proofs.word_of_pc_query

#print axioms Airbender.Delegation.Caller.Proofs.worker_addresses
#print axioms Airbender.Delegation.Caller.Proofs.filtered_architectural_tokens

#print axioms Airbender.Trace.Proofs.Transfer.partition_steps
#print axioms Airbender.Trace.Proofs.Transfer.prefix_reads_covered
#print axioms Airbender.Trace.Proofs.Transfer.split_at
#print axioms Tests.TransferSplit.timestamp_cut
#print axioms Tests.TransferSplit.future_value_rejected
#print axioms Tests.TransferSplit.suffix_read_rejected
#print axioms Airbender.Trace.Proofs.Transfer.produced_bounds_of_seed
#print axioms Airbender.Trace.Proofs.Transfer.windowSteps
#print axioms Airbender.Delegation.Proofs.transfer_write_rules
#print axioms Airbender.Delegation.Proofs.rowWriteTime
#print axioms Airbender.Delegation.Proofs.windowRows
#print axioms Airbender.Delegation.Proofs.row_write_time
#print axioms Airbender.Delegation.Proofs.native_window_steps
#print axioms Tests.DelegationMemory.native_window_keeps_all_ports
#print axioms Airbender.Delegation.Proofs.transferData
#print axioms Airbender.Delegation.Row.writeTime
#print axioms Airbender.Delegation.MemoryData.windowRows
#print axioms Airbender.Delegation.MemoryData.prefixRows
#print axioms Airbender.Blake2G.Proofs.control_edges
#print axioms Airbender.Delegation.Proofs.native_prefix_steps
#print axioms Tests.Blake2GMemory.complete_request_controls_repeat
#print axioms Tests.Blake2RoundCall.completion_does_not_restart
#print axioms Tests.KeccakSchedule.completion_does_not_restart
#print axioms Airbender.Delegation.Caller.windowCallers
#print axioms Airbender.Delegation.Caller.RequestWindowBinding
#print axioms Airbender.Delegation.Caller.Proofs.WindowFacts
#print axioms Airbender.Delegation.Caller.Proofs.worker_write_time
#print axioms Airbender.Delegation.Caller.Proofs.caller_window_clock
#print axioms Airbender.Delegation.Caller.Proofs.request_window
#print axioms Airbender.Delegation.Caller.Proofs.window_call_count
#print axioms Airbender.Delegation.Caller.Proofs.window_hash_calls
#print axioms Airbender.Trace.Proofs.stride_window_weight
#print axioms Airbender.Trace.Proofs.sum_indicators
#print axioms Airbender.Trace.Proofs.native_window_count
#print axioms Airbender.UnifiedReduced.Caller.ControlLiteral
#print axioms Airbender.UnifiedReduced.Caller.hashPreparation
#print axioms Airbender.Blake2Round.Proofs.ControlMatchingInputs
#print axioms Airbender.Blake2Round.Proofs.matching_rounds
#print axioms Airbender.Blake2Round.Proofs.matching_masks
#print axioms Airbender.Trace.Proofs.native_suffix_count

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
#print axioms Airbender.Trace.WordColumns.code_u16
#print axioms Airbender.Trace.WordColumns.evaluate_u16

#print axioms Airbender.UnifiedReduced.Caller.WindowsOrdered
#print axioms Airbender.UnifiedReduced.Caller.HashWindow
#print axioms Airbender.UnifiedReduced.Caller.HashWindow.interval
#print axioms Tests.ControlPreparation.overlapping_or_unaligned_sequences_rejected

#print axioms Airbender.UnifiedReduced.Caller.RoundRegion

#print axioms Airbender.AddSub.Proofs.rv_trace_soundness
#print axioms Airbender.Trace.RVValues.rv_pooled_value_bounds
#print axioms Airbender.AddSub.rv_soundness
#print axioms Airbender.JumpBranchSlt.Comparison.rv_soundness
#print axioms Airbender.JumpBranchSlt.Branch.rv_soundness
#print axioms Airbender.JumpBranchSlt.Jump.rv_soundness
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
#print axioms Airbender.MulDiv.rv_soundness
#print axioms Airbender.MulDiv.Proofs.rv_trace_soundness
#print axioms Airbender.MulDiv.Proofs.rv_row_result
#print axioms Airbender.MulDiv.Proofs.rv_pooled_fields
#print axioms Airbender.MulDiv.Proofs.rv_query_facts
#print axioms Airbender.MulDiv.Proofs.rv_muldiv_row_operands
#print axioms Airbender.ShiftBinop.rv_soundness
#print axioms Airbender.ShiftBinop.Proofs.rv_trace_soundness
#print axioms Airbender.ShiftBinop.Proofs.rv_fields
#print axioms Airbender.ShiftBinop.Proofs.rv_query_facts
#print axioms Airbender.ShiftBinop.Proofs.rv_binary_destination
#print axioms Airbender.ShiftBinop.Proofs.rv_binary_register
#print axioms Airbender.ShiftBinop.Proofs.rv_binary_immediate
#print axioms Airbender.ShiftBinop.Proofs.rv_shift_register_amount
#print axioms Airbender.ShiftBinop.Proofs.rv_shift_immediate_amount
#print axioms Airbender.ShiftBinop.Proofs.rv_shift_value
#print axioms Airbender.ShiftBinop.Proofs.rv_row_value
#print axioms Airbender.ShiftBinop.Proofs.rv_shift_row_operands
#print axioms Airbender.ShiftBinop.Proofs.rv_shift_zero_read
#print axioms Airbender.ShiftBinop.Proofs.rv_value_second
#print axioms Airbender.ShiftBinop.Proofs.rv_exec_row
#print axioms Airbender.WordMemory.rv_soundness
#print axioms Airbender.WordMemory.Proofs.rv_trace_soundness
#print axioms Airbender.WordMemory.Proofs.rv_row_port_reads
#print axioms Airbender.WordMemory.Proofs.rv_word_fields
#print axioms Airbender.WordMemory.Proofs.rv_query_facts
#print axioms Airbender.Trace.RVValues.rv_rom_member
#print axioms Airbender.Trace.RVValues.rv_rom_read
#print axioms Airbender.SubwordMemory.rv_soundness
#print axioms Airbender.SubwordMemory.Proofs.rv_trace_soundness
#print axioms Airbender.SubwordMemory.Proofs.rv_pooled_fields
#print axioms Airbender.SubwordMemory.Proofs.rv_query_facts
#print axioms Airbender.SubwordMemory.Proofs.rv_ram_load_data
#print axioms Airbender.SubwordMemory.Proofs.rv_rom_load_data
#print axioms Airbender.Verification.rv_extend_subword_limbs
#print axioms Airbender.Verification.rv_subword_load_extension
#print axioms Airbender.Verification.rv_subword_packed_extension
#print axioms Airbender.Verification.rv_subword_rom_result
#print axioms Airbender.Trace.Proofs.rv_row_port_reads3
#print axioms RV.write_byte
#print axioms RV.read_byte
#print axioms RV.read_subword
#print axioms RV.write_subword
#print axioms RV.exec_load_subword
#print axioms RV.exec_store_subword
#print axioms Airbender.UnifiedReduced.rv_execution_soundness
#print axioms Airbender.UnifiedReduced.boot_ram_zero
#print axioms Airbender.Trace.rv_pooled_native_soundness
#print axioms Airbender.Trace.boot_ram_zero
#print axioms Airbender.Trace.NonDeterminism.Pooled.rv_native_soundness
#print axioms Airbender.UnifiedReduced.Proofs.RV.rv_trace_execution
#print axioms Airbender.Trace.Proofs.rv_realizes
#print axioms Airbender.Delegation.rv_native_memory_execution
#print axioms Airbender.Delegation.rv_operation_memory_soundness
#print axioms Airbender.Delegation.rv_memory_soundness
#print axioms Airbender.Delegation.Proofs.rv_native_memory_execution
#print axioms Airbender.Delegation.Proofs.rv_native_memory_execution_at_boundary
#print axioms Airbender.Delegation.Proofs.rv_native_history
#print axioms Airbender.Delegation.SeedProofs.memory_soundness
#print axioms Airbender.Delegation.SeedProofs.operation_word_bounds
#print axioms Airbender.Trace.Proofs.Transfer.rv_native_history_at_boundary
#print axioms Airbender.Trace.Proofs.Transfer.rv_terminal_reads_at_boundary
#print axioms Airbender.Trace.Proofs.rv_history_cell_frame
#print axioms Airbender.Trace.Proofs.rv_history_access_execution
#print axioms Airbender.Trace.rv_airbender_soundness
#print axioms Airbender.Trace.rv_native_boot_soundness
#print axioms Airbender.JumpBranchSlt.rv_trace_soundness
#print axioms Airbender.MulDiv.rv_trace_soundness
#print axioms Airbender.ShiftBinop.rv_trace_soundness
#print axioms Airbender.SubwordMemory.rv_ram_trace_soundness
#print axioms Airbender.Trace.Proofs.rv_family_realizes
#print axioms Airbender.Trace.Proofs.rv_family_row_steps
#print axioms Airbender.Blake2G.Native.rv_workvector_soundness
#print axioms Airbender.Blake2G.Native.rv_workvector_soundness_generic
#print axioms Airbender.Blake2G.Native.rv_workvector_boundary_soundness
#print axioms Airbender.Blake2G.Native.rv_window_soundness
#print axioms Airbender.Blake2G.Native.rv_window_soundness_generic
#print axioms Airbender.Blake2G.Native.rv_operation_execution
#print axioms Airbender.Blake2G.Proofs.rv_workvector_binding_at_boundary
#print axioms Airbender.Blake2G.Proofs.rv_window_binding
#print axioms Airbender.Blake2G.Proofs.g_call_link
#print axioms Airbender.Delegation.Proofs.calls_replicate_link
#print axioms Airbender.Delegation.Proofs.rv_trace_mapping_same
#print axioms Airbender.Blake2Round.Native.rv_operation_execution
#print axioms Airbender.Blake2Round.Native.rv_compression_soundness
#print axioms Airbender.Blake2Round.Native.rv_compression_soundness_generic
#print axioms Airbender.Blake2Round.Native.rv_compression_boundary_soundness
#print axioms Airbender.Blake2Round.Native.rv_window_soundness
#print axioms Airbender.Blake2Round.Native.rv_window_soundness_generic
#print axioms Airbender.Blake2Round.Proofs.rv_compression_binding_at_boundary
#print axioms Airbender.Blake2Round.Proofs.rv_window_binding
#print axioms Airbender.Blake2Round.Proofs.round_call_link
#print axioms Airbender.Blake2Round.Proofs.step_effect
#print axioms Airbender.Keccak.Native.rv_permutation_boundary_soundness
#print axioms Airbender.Keccak.Native.rv_permutation_soundness
#print axioms Airbender.Keccak.Native.rv_permutation_soundness_generic
#print axioms Airbender.Keccak.Native.rv_operation_execution
#print axioms Airbender.Keccak.Native.rv_window_soundness
#print axioms Airbender.Keccak.Native.rv_window_soundness_generic
#print axioms Airbender.Keccak.Proofs.rv_permutation_binding_at_boundary
#print axioms Airbender.Keccak.Proofs.rv_window_binding
#print axioms Airbender.Keccak.Proofs.keccak_call_link
#print axioms Airbender.Keccak.Proofs.special5_step_nat
#print axioms Airbender.Keccak.Split.Native.rv_operation_execution
#print axioms Airbender.Keccak.Split.Native.rv_permutation_soundness
#print axioms Airbender.Keccak.Split.Native.Proofs.rv_call_chain
#print axioms Airbender.Keccak.Split.Call.Proofs.split_call_link
#print axioms Airbender.Keccak.Split.Call.Proofs.f1600_step_nat
#print axioms Airbender.Delegation.Proofs.calls_list_link
#print axioms Airbender.Bigint.Memory.rv_addresses_soundness
#print axioms Airbender.Bigint.Native.rv_operation_execution
#print axioms Airbender.Bigint.Proofs.rv_bigint_call
#print axioms Airbender.Bigint.Proofs.row_operation
#print axioms Airbender.Delegation.Proofs.rv_row_call
#print axioms Airbender.Delegation.Caller.Proofs.rv_fields_delegate
#print axioms Airbender.Delegation.Caller.Proofs.rv_source_of_image
#print axioms Airbender.Delegation.Caller.Proofs.rv_source_call
#print axioms Airbender.Delegation.Caller.Proofs.rv_public_source
#print axioms Airbender.Delegation.Caller.Proofs.rv_query_csr
#print axioms Airbender.Delegation.Caller.Proofs.rv_query_selected
#print axioms Airbender.Delegation.Caller.Proofs.rv_query_pc
#print axioms Airbender.Delegation.Caller.Proofs.rv_caller_binding
#print axioms Airbender.Delegation.Caller.Proofs.rv_pc_binding
#print axioms Airbender.Delegation.Caller.Proofs.rv_caller_member
#print axioms Airbender.Delegation.Caller.Proofs.rv_caller_clocks_unique
#print axioms Airbender.Delegation.Caller.Proofs.rv_request_binding_checks
#print axioms Airbender.Delegation.Caller.Proofs.rv_request_binding
#print axioms Airbender.Delegation.Caller.Proofs.rv_unique_issued_worker
#print axioms Airbender.Delegation.Caller.Proofs.rv_request_worker_inputs
#print axioms Airbender.Delegation.Caller.Proofs.rv_request_memory_execution
#print axioms Airbender.Delegation.Caller.Proofs.rv_issued_worker_slot
#print axioms Airbender.Delegation.Caller.Proofs.rv_worker_schedule
#print axioms Airbender.Delegation.Caller.Proofs.rv_request_windows
#print axioms Airbender.Trace.Proofs.Transfer.rv_image_clocks
#print axioms Airbender.Trace.Proofs.Transfer.rv_initial_zero
#print axioms Airbender.Trace.Proofs.Transfer.rv_image_restriction
#print axioms Airbender.Trace.Proofs.Transfer.rv_boundary_inputs
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_write_clocks
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_memory_clocks
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_memory_order
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_memory_facts
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_zero_closed
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_source_values
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_memory_execution
#print axioms Airbender.Delegation.Caller.Proofs.rv_transfer_bounds
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_write_rules
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_word_bounds
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_operation_effects
#print axioms Airbender.Delegation.Caller.Proofs.rv_request_operation_effects
#print axioms Airbender.Delegation.Caller.Proofs.rv_worker_projection_accepted
#print axioms Airbender.Delegation.Caller.Proofs.rv_worker_projection_inputs
#print axioms Airbender.Delegation.Caller.Proofs.rv_span_keccak_control_cell
#print axioms Airbender.Delegation.Caller.Proofs.rv_hash_span_binding
#print axioms Airbender.Delegation.Caller.Proofs.rv_hash_span_result_mapping
#print axioms Airbender.Delegation.Caller.Proofs.rv_projected_shared_terminal
#print axioms Airbender.Delegation.Caller.Proofs.rv_shared_span_effects
#print axioms Airbender.Delegation.Caller.Proofs.rv_machine_ports_caller
#print axioms Airbender.Delegation.Caller.Proofs.rv_machine_ports_ordinary
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_write_clocks
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_memory_clocks
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_memory_facts
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_machine_member
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_worker_member
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_ordinary_source
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_machine_time
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_zero_rules
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_write_rules
#print axioms Airbender.Delegation.Caller.Proofs.rv_mixed_memory_effects
#print axioms Airbender.Delegation.Caller.Proofs.rv_bind_hash_window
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
#print axioms Airbender.UnifiedReduced.Caller.Proofs.chain_of_sequence
#print axioms Airbender.UnifiedReduced.Caller.Proofs.prepared_hash_chain_of_sequence
-- P4.2 non-vacuity (statements)
#print axioms Airbender.Delegation.rv_native_memory_execution_satisfiable
#print axioms Airbender.Delegation.rv_operation_memory_soundness_satisfiable
#print axioms Airbender.Delegation.rv_memory_soundness_satisfiable
#print axioms Airbender.Delegation.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.Keccak.Split.Native.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.Delegation.writes_range_checked_satisfiable
#print axioms Airbender.InitsTeardowns.writes_range_checked_satisfiable
#print axioms Airbender.Bigint.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Trace.rv_pooled_native_soundness_satisfiable
#print axioms Airbender.Trace.boot_ram_zero_satisfiable
#print axioms Airbender.Trace.NonDeterminism.Pooled.rv_native_soundness_satisfiable
#print axioms Airbender.Trace.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.Trace.writes_range_checked_satisfiable
#print axioms Airbender.Trace.teardowns_bounded_satisfiable
#print axioms Airbender.Trace.rv_airbender_soundness_satisfiable
#print axioms Airbender.Trace.rv_native_boot_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.rv_execution_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.boot_ram_zero_satisfiable
#print axioms Airbender.UnifiedReduced.no_zero_timestamp_writes_satisfiable
#print axioms Airbender.UnifiedReduced.writes_range_checked_satisfiable
#print axioms Airbender.UnifiedReduced.teardowns_bounded_satisfiable
#print axioms Airbender.Blake2G.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Keccak.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Keccak.Split.Native.rv_operation_execution_satisfiable
#print axioms Airbender.Keccak.Split.Native.writes_range_checked_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_operation_execution_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_memory_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_request_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_window_projection_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_window_schedule_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_projection_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_mixed_window_sequence_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_caller_cycles_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_control_preparation_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_control_preparation_window_soundness_satisfiable
#print axioms Airbender.JumpBranchSlt.rv_trace_soundness_satisfiable
#print axioms Airbender.MulDiv.rv_trace_soundness_satisfiable
#print axioms Airbender.ShiftBinop.rv_trace_soundness_satisfiable
#print axioms Airbender.SubwordMemory.rv_ram_trace_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_pc_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_requests_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_request_memory_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_operation_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_shared_memory_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_shared_operation_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_mixed_memory_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_worker_schedule_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_request_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_program_window_schedule_soundness_satisfiable
#print axioms Airbender.Blake2G.Native.rv_workvector_soundness_satisfiable
#print axioms Airbender.Blake2G.Native.rv_workvector_boundary_soundness_satisfiable
#print axioms Airbender.Blake2G.Native.rv_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_shared_span_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_request_hash_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_joint_hash_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_hash_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_hash_sequence_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_protocol_sequence_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_program_prepared_protocol_sequence_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_shared_span_soundness_satisfiable
#print axioms Airbender.Delegation.Caller.rv_request_hash_window_soundness_satisfiable
#print axioms Airbender.Keccak.Split.Native.rv_permutation_soundness_satisfiable
#print axioms Airbender.Keccak.Native.rv_permutation_soundness_satisfiable
#print axioms Airbender.Keccak.Native.rv_permutation_boundary_soundness_satisfiable
#print axioms Airbender.Keccak.Native.rv_window_soundness_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_compression_soundness_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_compression_boundary_soundness_satisfiable
#print axioms Airbender.Blake2Round.Native.rv_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_region_masks_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_masks_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_window_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Caller.rv_prepared_round_cycles_soundness_satisfiable

-- Separate witness conditions for the reviewed row claims.
#print axioms Airbender.AddSub.rv_satisfiable
#print axioms Airbender.MulDiv.rv_satisfiable
#print axioms Airbender.ShiftBinop.rv_satisfiable
#print axioms Airbender.SubwordMemory.rv_satisfiable
#print axioms Airbender.WordMemory.rv_satisfiable
#print axioms Airbender.JumpBranchSlt.Comparison.rv_satisfiable
#print axioms Airbender.JumpBranchSlt.Branch.rv_satisfiable
#print axioms Airbender.JumpBranchSlt.Jump.rv_satisfiable

-- Trace statement equivalence checks.
#print axioms Airbender.Trace.Restatement.RVAirbenderSoundnessClaim_restatement
#print axioms Airbender.Trace.Restatement.RVAirbenderSoundnessSatisfiableClaim_restatement
#print axioms Airbender.JumpBranchSlt.Restatement.RVTraceSoundnessClaim_restatement
#print axioms Airbender.JumpBranchSlt.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
#print axioms Airbender.MulDiv.Restatement.RVTraceSoundnessClaim_restatement
#print axioms Airbender.MulDiv.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
#print axioms Airbender.ShiftBinop.Restatement.RVTraceSoundnessClaim_restatement
#print axioms Airbender.ShiftBinop.Restatement.RVTraceSoundnessSatisfiableClaim_restatement
#print axioms Airbender.SubwordMemory.Restatement.RVRamTraceSoundnessClaim_restatement
#print axioms Airbender.SubwordMemory.Restatement.RVRamTraceSoundnessSatisfiableClaim_restatement

-- Explicit property contracts and their witness conditions.
#print axioms Airbender.InitsTeardowns.standalone_properties
#print axioms Airbender.InitsTeardowns.standalone_satisfiable
#print axioms Airbender.InitsTeardowns.unified_properties
#print axioms Airbender.InitsTeardowns.unified_satisfiable
#print axioms Airbender.Bigint.Memory.Restatement.property_restatement
#print axioms Airbender.Blake2G.Restatement.property_restatement

#print axioms Airbender.VerifierBoundary.terminal_state_soundness

#print axioms Airbender.VerifierBoundary.terminal_bound_soundness

#print axioms Airbender.VerifierBoundary.terminal_state_satisfiable

#print axioms Airbender.VerifierBoundary.terminal_bound_satisfiable

#print axioms Airbender.AddSub.Proofs.modular_canonical_output

#print axioms Airbender.AddSub.Proofs.modular_result_of_equations

#print axioms Airbender.AddSub.Proofs.modular_result

#print axioms Airbender.AddSub.Modular.arithmeticResult_rv

#print axioms Airbender.Compiler.addSub_cached_description

#print axioms Airbender.Compiler.bigint_cached_description

#print axioms Airbender.Compiler.blakeG_cached_description

#print axioms Airbender.Compiler.blakeRound_cached_description

#print axioms Airbender.Compiler.jumpBranch_cached_description

#print axioms Airbender.Compiler.keccak_cached_description

#print axioms Airbender.Compiler.mulDiv_cached_description

#print axioms Airbender.Compiler.shiftBinop_cached_description

#print axioms Airbender.Compiler.subwordMemory_cached_description

#print axioms Airbender.Compiler.unified_cached_description

#print axioms Airbender.Compiler.wordMemory_cached_description

#print axioms Airbender.InitsTeardowns.Native.standalone_binding

#print axioms Airbender.InitsTeardowns.Native.standalone_soundness

#print axioms Airbender.InitsTeardowns.Native.standalone_satisfiable

#print axioms Airbender.InitsTeardowns.Native.unified_binding

#print axioms Airbender.InitsTeardowns.Native.unified_soundness

#print axioms Airbender.InitsTeardowns.Native.unified_satisfiable

#print axioms Airbender.Blake2Round.Mask.soundness

#print axioms Airbender.Blake2Round.Mask.satisfiable

#print axioms Airbender.Trace.Machine.unrolled_full_unsigned

#print axioms Airbender.Trace.Machine.unrolled_reduced

#print axioms Airbender.Trace.Machine.unified

#print axioms Airbender.Trace.Machine.padded_unrolled_full_unsigned

#print axioms Airbender.Trace.Machine.padded_unrolled_reduced

#print axioms Airbender.Trace.Machine.padded_unified

#print axioms Airbender.PaddingBoundary.contribution_soundness

#print axioms Airbender.PaddingBoundary.product_soundness

#print axioms Airbender.PaddingBoundary.projection

#print axioms RV.ValidUse.bigint_reference

#print axioms RV.ValidUse.g_reference

#print axioms RV.ValidUse.round_reference

#print axioms RV.ValidUse.hash_reference

#print axioms RV.ValidUse.split_keccak_reference

#print axioms RV.ValidUse.special5_reference

#print axioms Airbender.Trace.Machine.unrolled_hash_segmentation

#print axioms Airbender.Trace.Machine.unified_hash_segmentation

#print axioms Airbender.Trace.Machine.unrolled_code_hash_segmentation

#print axioms Airbender.Trace.Machine.unified_code_hash_segmentation

#print axioms Airbender.Compiler.addSub_cached_arithmetic

#print axioms Airbender.Compiler.bigint_cached_arithmetic

#print axioms Airbender.Compiler.blakeG_cached_arithmetic

#print axioms Airbender.Compiler.blakeRound_cached_arithmetic

#print axioms Airbender.Compiler.jumpBranch_cached_arithmetic

#print axioms Airbender.Compiler.keccak_cached_arithmetic

#print axioms Airbender.Compiler.mulDiv_cached_arithmetic

#print axioms Airbender.Compiler.shiftBinop_cached_arithmetic

#print axioms Airbender.Compiler.subwordMemory_cached_arithmetic

#print axioms Airbender.Compiler.unified_cached_arithmetic

#print axioms Airbender.Compiler.wordMemory_cached_arithmetic

#print axioms Airbender.Compiler.NativeLookups.cached_lookup_selectors
#print axioms Airbender.Compiler.NativeLookups.cached_lookup_selectors_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native

#print axioms Airbender.Trace.Machine.Native.unified_from_native

#print axioms Airbender.decode_is_sail_satisfiable

#print axioms Airbender.step_is_airbender_satisfiable

#print axioms Airbender.run_is_airbender

#print axioms Airbender.agree_exists

#print axioms Airbender.fetch_keeps_configured

#print axioms Airbender.run_is_airbender_satisfiable

#print axioms Airbender.agree_exists_satisfiable

#print axioms Airbender.fetch_keeps_configured_satisfiable

#print axioms Airbender.Trace.Machine.unrolled_full_unsigned_sail

#print axioms Airbender.Trace.Machine.unrolled_reduced_sail

#print axioms Airbender.Trace.Machine.unified_sail

#print axioms Airbender.Bigint.Memory.rv_addresses_soundness_satisfiable

#print axioms Airbender.Blake2G.soundness_satisfiable

#print axioms Airbender.PCState.outgoing_bounds_satisfiable

#print axioms Airbender.Compiler.addSub_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.bigint_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.blakeG_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.blakeRound_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.jumpBranch_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.keccak_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.mulDiv_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.shiftBinop_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.subwordMemory_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.unified_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.wordMemory_cached_arithmetic_satisfiable

#print axioms RV.calls_run_satisfiable

#print axioms RV.blake_compress_run_satisfiable

#print axioms RV.blake_hash_run_satisfiable

#print axioms RV.blake_compress_run10_satisfiable

#print axioms RV.blake_hash_run10_satisfiable

#print axioms RV.blake_g_run_satisfiable

#print axioms RV.blake_g_run10_satisfiable

#print axioms RV.keccak_special5_run_satisfiable

#print axioms RV.keccak_f1600_run_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.unified_from_native_satisfiable

#print axioms Airbender.PaddingBoundary.contribution_satisfiable

#print axioms RV.ValidUse.bigint_reference_satisfiable

#print axioms RV.ValidUse.g_reference_satisfiable

#print axioms RV.ValidUse.round_reference_satisfiable

#print axioms RV.ValidUse.hash_reference_satisfiable

#print axioms RV.ValidUse.split_keccak_reference_satisfiable

#print axioms RV.ValidUse.special5_reference_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native_sail

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native_sail

#print axioms Airbender.Trace.Machine.Native.unified_from_native_sail

#print axioms Airbender.Json.parse_sound_satisfiable

#print axioms Airbender.Json.text_unique_satisfiable

#print axioms Airbender.decode_satisfiable

#print axioms Airbender.placements_satisfiable

#print axioms Airbender.PaddingBoundary.product_satisfiable

#print axioms Airbender.PaddingBoundary.projection_satisfiable

#print axioms Airbender.Trace.Machine.unrolled_full_unsigned_satisfiable

#print axioms Airbender.Trace.Machine.unrolled_reduced_satisfiable

#print axioms Airbender.Trace.Machine.unified_satisfiable

#print axioms Airbender.Trace.Machine.padded_unrolled_full_unsigned_satisfiable

#print axioms Airbender.Trace.Machine.padded_unrolled_reduced_satisfiable

#print axioms Airbender.Trace.Machine.padded_unified_satisfiable

#print axioms Airbender.Trace.Machine.unrolled_hash_segmentation_satisfiable

#print axioms Airbender.Trace.Machine.unified_hash_segmentation_satisfiable

#print axioms Airbender.Trace.Machine.unrolled_code_hash_segmentation_satisfiable

#print axioms Airbender.Trace.Machine.unified_code_hash_segmentation_satisfiable

#print axioms Airbender.Trace.Machine.unrolled_full_unsigned_sail_satisfiable

#print axioms Airbender.Trace.Machine.unrolled_reduced_sail_satisfiable

#print axioms Airbender.Trace.Machine.unified_sail_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_full_from_native_sail_satisfiable

#print axioms Airbender.Trace.Machine.Native.unrolled_reduced_from_native_sail_satisfiable

#print axioms Airbender.Trace.Machine.Native.unified_from_native_sail_satisfiable

#print axioms Airbender.Compiler.keccakColumnParity_cached_description

#print axioms Airbender.Compiler.keccakColumnParity_cached_arithmetic

#print axioms Airbender.Compiler.keccakColumnParity_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.keccakThetaRho_cached_description

#print axioms Airbender.Compiler.keccakThetaRho_cached_arithmetic

#print axioms Airbender.Compiler.keccakThetaRho_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.keccakChi5_cached_description

#print axioms Airbender.Compiler.keccakChi5_cached_arithmetic

#print axioms Airbender.Compiler.keccakChi5_cached_arithmetic_satisfiable

#print axioms Airbender.Compiler.NativeWorkerLookups.cached_worker_lookup_selectors

#print axioms Airbender.Compiler.NativeWorkerLookups.cached_worker_lookup_selectors_satisfiable

#print axioms Airbender.Compiler.cached_worker_certificates_satisfiable

#print axioms Airbender.Compiler.native_standard_worker_row

#print axioms Airbender.Compiler.native_split_worker_row

#print axioms RV.Delegation.blake_round_one_hot

#print axioms RV.Delegation.blake_round_one_hot_satisfiable

#print axioms Airbender.Compiler.cached_add_sub_certificate_satisfiable

#print axioms Airbender.Compiler.cached_jump_branch_certificate_satisfiable

#print axioms Airbender.Compiler.cached_mul_div_certificate_satisfiable

#print axioms Airbender.Compiler.cached_shift_binop_certificate_satisfiable

#print axioms Airbender.Compiler.cached_word_memory_certificate_satisfiable

#print axioms Airbender.Compiler.cached_subword_memory_certificate_satisfiable

#print axioms Airbender.Compiler.cached_unified_certificate_satisfiable

#print axioms Airbender.run_sail_simulation

#print axioms Airbender.run_sail_simulation_satisfiable

#print axioms Airbender.Compiler.NativeMemory.state_token_matching

#print axioms Airbender.Compiler.NativeMemory.state_token_matching_satisfiable

#print axioms Airbender.Compiler.addSub_cached_memory

#print axioms Airbender.Compiler.addSub_cached_memory_satisfiable

#print axioms Airbender.Compiler.jumpBranch_cached_memory

#print axioms Airbender.Compiler.jumpBranch_cached_memory_satisfiable

#print axioms Airbender.Compiler.mulDiv_cached_memory

#print axioms Airbender.Compiler.mulDiv_cached_memory_satisfiable

#print axioms Airbender.Compiler.shiftBinop_cached_memory

#print axioms Airbender.Compiler.shiftBinop_cached_memory_satisfiable

#print axioms Airbender.Compiler.subwordMemory_cached_memory

#print axioms Airbender.Compiler.subwordMemory_cached_memory_satisfiable

#print axioms Airbender.Compiler.wordMemory_cached_memory

#print axioms Airbender.Compiler.wordMemory_cached_memory_satisfiable

#print axioms Airbender.Compiler.unified_cached_memory

#print axioms Airbender.Compiler.unified_cached_memory_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_full_from_native

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_full_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native

#print axioms Airbender.Trace.Machine.Native.padded_unrolled_reduced_from_native_satisfiable

#print axioms Airbender.Trace.Machine.Native.padded_unified_from_native

#print axioms Airbender.Trace.Machine.Native.padded_unified_from_native_satisfiable

#print axioms Airbender.InitsTeardowns.shared_bytes

#print axioms Airbender.Compiler.bigint_cached_memory

#print axioms Airbender.Compiler.bigint_cached_memory_satisfiable

#print axioms Airbender.machine_run_is_sequential

#print axioms Airbender.machine_run_is_sequential_satisfiable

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

#print axioms Airbender.Compiler.unrolled_memory_composition

#print axioms Airbender.Compiler.unrolled_memory_composition_satisfiable

#print axioms Airbender.Compiler.unified_memory_composition

#print axioms Airbender.Compiler.unified_memory_composition_satisfiable

#print axioms Airbender.Compiler.program_certificate_ram_products

#print axioms Airbender.Compiler.program_certificate_ram_products_satisfiable

#print axioms Airbender.Compiler.unified_certificate_ram_products

#print axioms Airbender.Compiler.unified_certificate_ram_products_satisfiable

#print axioms Airbender.Compiler.worker_certificate_ram_products

#print axioms Airbender.Compiler.worker_certificate_ram_products_satisfiable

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

#print axioms Airbender.Bigint.setup_import
#print axioms Airbender.Blake2G.Control.setup_import
#print axioms Airbender.Keccak.Controller.setup_import
#print axioms Airbender.Compiler.NativeWorkerSetup.setup_import
#print axioms Airbender.Verification.shift_binop_import
#print axioms Airbender.Compiler.NativeFixedRows.add_sub_import
#print axioms Airbender.Compiler.NativeFixedRows.jump_branch_import
#print axioms Airbender.Compiler.NativeFixedRows.mul_div_import
#print axioms Airbender.Compiler.NativeFixedRows.word_memory_import
#print axioms Airbender.Compiler.NativeSetups.range13_import
#print axioms Airbender.Compiler.NativeSetups.cpu_ranges_import
#print axioms Airbender.Compiler.NativeFixedRows.subword_memory_import
#print axioms Airbender.Compiler.NativeFixedRows.unified_import
#print axioms Airbender.Blake2Round.setup_import
#print axioms Airbender.Keccak.Split.ColumnParity.setup_import
#print axioms Airbender.Keccak.Split.ThetaRho.setup_import
#print axioms Airbender.Keccak.Split.Chi5.setup_import

#print axioms Airbender.InitsTeardowns.shared_bytes_satisfiable

-- Canonical extension values of the certificate RAM outputs.

#print axioms Airbender.Compiler.MemoryPortsNative.AddSubCached.canonical_holds

#print axioms Airbender.Compiler.MemoryPortsNative.JumpBranchCached.canonical_holds

#print axioms Airbender.Compiler.MemoryPortsNative.MulDivCached.canonical_holds

#print axioms Airbender.Compiler.MemoryPortsNative.ShiftBinopCached.canonical_holds

#print axioms Airbender.Compiler.MemoryPortsNative.SubwordMemoryCached.canonical_holds

#print axioms Airbender.Compiler.MemoryPortsNative.UnifiedCached.canonical_holds

#print axioms Airbender.Compiler.MemoryPortsNative.WordMemoryCached.canonical_holds

#print axioms Airbender.Compiler.programCanonical_holds

#print axioms Airbender.Compiler.unifiedCanonical_holds

#print axioms Airbender.Compiler.workerProgramValues_holds

#print axioms Airbender.UnifiedReduced.Proth120.artifact_import
#print axioms Airbender.UnifiedReduced.Proth120.row_source_import
#print axioms Airbender.UnifiedReduced.Proth120.layout_metadata_import
#print axioms Airbender.UnifiedReduced.Proth120.clock_advance
#print axioms Airbender.UnifiedReduced.Proth120.clock_advance_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.result_certificate
#print axioms Airbender.UnifiedReduced.Proth120.modular_result
#print axioms Airbender.UnifiedReduced.Proth120.modular_result_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.window_tokens
#print axioms Airbender.UnifiedReduced.Proth120.window_tokens_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.row_soundness
#print axioms Airbender.UnifiedReduced.Proth120.row_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.native_import
#print axioms Airbender.UnifiedReduced.Proth120.native_import_projection
#print axioms Airbender.UnifiedReduced.Proth120.native_arithmetic
#print axioms Airbender.UnifiedReduced.Proth120.native_arithmetic_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.native_row
#print axioms Airbender.UnifiedReduced.Proth120.native_row_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.native_step_soundness
#print axioms Airbender.UnifiedReduced.Proth120.native_step_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.trace_soundness
#print axioms Airbender.UnifiedReduced.Proth120.trace_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.native_trace_soundness
#print axioms Airbender.UnifiedReduced.Proth120.native_trace_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.csr_row_soundness
#print axioms Airbender.UnifiedReduced.Proth120.csr_row_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.padded_trace_soundness
#print axioms Airbender.UnifiedReduced.Proth120.padded_trace_soundness_satisfiable

#print axioms Airbender.UnifiedReduced.Proth120.NativeRAM.output_products

#print axioms Airbender.UnifiedReduced.Modular.babyBear_certificate
#print axioms Airbender.UnifiedReduced.Modular.babyBear_result

#print axioms Airbender.UnifiedReduced.Modular.babyBear_result_satisfiable

#print axioms Airbender.UnifiedReduced.Standard.Proofs.RV.row_step_field
#print axioms Airbender.UnifiedReduced.Standard.clock_equations
#print axioms Airbender.UnifiedReduced.Modular.soundness
#print axioms Airbender.UnifiedReduced.Standard.native_execution
#print axioms Airbender.UnifiedReduced.Standard.native_execution_satisfiable

#print axioms Airbender.Compiler.NativeExtension.Unified.arithmetic_complete
#print axioms Airbender.UnifiedReduced.Proth120.Completeness.arithmetic_complete
#print axioms Airbender.UnifiedReduced.Proth120.Completeness.arithmetic_iff
#print axioms Airbender.UnifiedReduced.Standard.Completeness.multiply_executes
#print axioms Airbender.UnifiedReduced.Standard.Completeness.multiply_no_proth120_row
#print axioms Airbender.UnifiedReduced.Standard.Completeness.aliased_blake_executes
#print axioms Airbender.UnifiedReduced.Standard.Completeness.aliased_blake_repeats_address

#print axioms Airbender.UnifiedReduced.Standard.Completeness.multiply_result
#print axioms Airbender.UnifiedReduced.Standard.Completeness.multiply_native_rows_empty
#print axioms Airbender.UnifiedReduced.Standard.Completeness.multiply_no_native_trace

#print axioms Airbender.UnifiedReduced.Proth120.Completeness.publicRows_complete
#print axioms Airbender.UnifiedReduced.Proth120.Completeness.row_complete
#print axioms Airbender.UnifiedReduced.Modular.Construction.linear_equation
#print axioms Airbender.UnifiedReduced.Modular.Construction.linear_quotient_bound
#print axioms Airbender.UnifiedReduced.Modular.Construction.product_equation
#print axioms Airbender.UnifiedReduced.Modular.Construction.product_quotient_bound
#print axioms Airbender.UnifiedReduced.Modular.Construction.output_rv

#print axioms Airbender.Compiler.NativeExtension.Unified.native_of_equations
#print axioms Airbender.UnifiedReduced.Modular.Construction.source_witness
#print axioms Airbender.UnifiedReduced.Modular.Construction.native_arithmetic_witness
#print axioms Airbender.UnifiedReduced.Modular.Construction.proth120_native_row

#print axioms Airbender.Trace.Construction.memory_permutation
#print axioms Airbender.Trace.Construction.encoded_state_permutation
#print axioms Airbender.Trace.Construction.execution_of_run
#print axioms Airbender.Trace.Construction.run_of_execution
#print axioms Airbender.Trace.Construction.Clock.comparison_bounds
#print axioms Airbender.Trace.Construction.Clock.comparison_equations
#print axioms Airbender.Trace.Construction.Clock.decode_encode
#print axioms Airbender.UnifiedReduced.Modular.FrameConstruction.Parameters.source
#print axioms Airbender.UnifiedReduced.Modular.FrameConstruction.Parameters.native
#print axioms Airbender.UnifiedReduced.Modular.FrameConstruction.native_row
#print axioms Airbender.UnifiedReduced.Modular.FrameConstruction.setup_tag
#print axioms Airbender.UnifiedReduced.Modular.FrameConstruction.native_row_exists
#print axioms Airbender.UnifiedReduced.Modular.FrameConstruction.native_row_complete
#print axioms Airbender.UnifiedReduced.Standard.Construction.Nop.equations
#print axioms Airbender.UnifiedReduced.Standard.Construction.Nop.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Nop.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Nop.native_row_exists
#print axioms Airbender.UnifiedReduced.Standard.Construction.Nop.Witness.native_row
#print axioms Airbender.Trace.Construction.TimedMemory.previous_strict_per_cell
#print axioms Airbender.Trace.Construction.TimedMemory.native_permutation
#print axioms Airbender.Trace.Construction.native_tokens
#print axioms Airbender.Trace.Construction.WordEncoding.toBitVec
#print axioms Airbender.UnifiedReduced.Standard.Construction.Arithmetic.equations
#print axioms Airbender.UnifiedReduced.Standard.Construction.Arithmetic.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Arithmetic.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Arithmetic.result_word
#print axioms Airbender.UnifiedReduced.Standard.Construction.Arithmetic.native_row_complete
#print axioms Airbender.UnifiedReduced.Standard.Construction.Arithmetic.Witness.native_row

#print axioms Airbender.Trace.Construction.Registers.history
#print axioms Airbender.Trace.Construction.RegisterSchedule.previous_earlier
#print axioms Airbender.Trace.Construction.RegisterTokens.imported_edges
#print axioms Airbender.Trace.Construction.RegisterEvents.history
#print axioms Airbender.Trace.Construction.RegisterRow.Certificate.step
#print axioms Airbender.Trace.Construction.RegisterRow.Certificate.memory
#print axioms Airbender.Trace.Construction.RegisterRow.Path.native_inputs
#print axioms Airbender.Trace.Construction.RegisterRow.build_path
#print axioms Airbender.Trace.Construction.RegisterRow.complete
#print axioms Airbender.Trace.Construction.RegisterRow.Witness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.Bytes.checked
#print axioms Airbender.UnifiedReduced.Standard.Construction.Bytes.equations
#print axioms Airbender.UnifiedReduced.Standard.Construction.Binary.fixed_row
#print axioms Airbender.UnifiedReduced.Standard.Construction.Binary.pooled
#print axioms Airbender.UnifiedReduced.Standard.Construction.Binary.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Binary.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Binary.native_row_exists
#print axioms Airbender.Trace.Construction.RegisterRow.BinaryWitness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate.padded_bytes
#print axioms Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate.native_row_exists
#print axioms Airbender.Trace.Construction.RegisterRow.ImmediateWitness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.Rotate.low_parts
#print axioms Airbender.UnifiedReduced.Standard.Construction.Rotate.high_parts
#print axioms Airbender.UnifiedReduced.Standard.Construction.Rotate.fixed_row
#print axioms Airbender.UnifiedReduced.Standard.Construction.Rotate.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Rotate.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Rotate.native_row_exists
#print axioms Airbender.Trace.Construction.RegisterRow.RotateWitness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.Shift.amount_bound
#print axioms Airbender.UnifiedReduced.Standard.Construction.Shift.fixed_row
#print axioms Airbender.UnifiedReduced.Standard.Construction.Shift.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Shift.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Shift.native_row_exists
#print axioms Airbender.Trace.Construction.RegisterRow.ShiftWitness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.Comparison.checked
#print axioms Airbender.UnifiedReduced.Standard.Construction.Comparison.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Comparison.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Comparison.native_row_exists
#print axioms Airbender.Trace.Construction.RegisterRow.ComparisonWitness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.Control.key_resolution
#print axioms Airbender.UnifiedReduced.Standard.Construction.Control.branch_resolved
#print axioms Airbender.UnifiedReduced.Standard.Construction.Control.target_aligned
#print axioms Airbender.UnifiedReduced.Standard.Construction.Control.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Control.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Control.native_row_exists
#print axioms Airbender.Trace.Construction.RegisterRow.ControlWitness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.checked
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.native_row_exists
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.Witness.load_row
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.Witness.store_row
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.Witness.load_words

#print axioms Airbender.Trace.Construction.CellUpdate.consistent_update
#print axioms Airbender.Trace.Construction.CellHistory.history
#print axioms Airbender.Trace.Construction.CellState.consistent_next
#print axioms Airbender.Trace.Construction.CellView.imported_tokens
#print axioms Airbender.Trace.Construction.CellInitial.initial_image
#print axioms Airbender.Trace.Construction.CellRow.Certificate.step
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.conditions
#print axioms Airbender.UnifiedReduced.Standard.Construction.Memory.buildCellRow
#print axioms Airbender.Trace.Construction.CellRow.complete
#print axioms Airbender.Trace.Construction.CellRow.MemoryWitness.native_trace

#print axioms Airbender.UnifiedReduced.Standard.Construction.CSR.checked
#print axioms Airbender.UnifiedReduced.Standard.Construction.CSR.source_holds
#print axioms Airbender.UnifiedReduced.Standard.Construction.CSR.native
#print axioms Airbender.UnifiedReduced.Standard.Construction.CSR.native_row_exists
#print axioms Airbender.UnifiedReduced.Standard.Construction.CSR.head
#print axioms Airbender.UnifiedReduced.Standard.Construction.CSR.buildCellRow
#print axioms Airbender.Trace.Construction.Stream.Path.ports
#print axioms Airbender.Trace.Construction.CellRow.Path.stream
#print axioms Airbender.Trace.Construction.CellRow.Path.input_drop
#print axioms Airbender.Trace.Construction.CellRow.complete_with_stream
#print axioms Airbender.Trace.Construction.CellRow.CSRWitness.native_trace

#print axioms Airbender.Compiler.SourceCorrespondence.checked_source
#print axioms Airbender.Compiler.NativeExtension.BlakeG.source_of_equations
#print axioms Airbender.Compiler.NativeExtension.BlakeG.native_of_equations
#print axioms Airbender.Compiler.NativeExtension.BlakeRound.source_of_equations
#print axioms Airbender.Compiler.NativeExtension.BlakeRound.native_of_equations
#print axioms Airbender.Compiler.WorkerWitnesses.Parameterized.blakeG
#print axioms Airbender.Compiler.WorkerWitnesses.Parameterized.blakeRound

#print axioms Airbender.UnifiedReduced.Proth120.execution_completeness
#print axioms Airbender.UnifiedReduced.Proth120.execution_completeness_satisfiable

#print axioms Airbender.Bigint.Multiplication.Proofs.column_terms_value
#print axioms Airbender.Bigint.Construction.additive_step
#print axioms Airbender.Bigint.Construction.product_carry_le
#print axioms Airbender.Bigint.Construction.product_carry_bound
#print axioms Airbender.Bigint.Construction.product_last_bound
#print axioms Airbender.Bigint.Construction.equations
#print axioms Airbender.Bigint.Construction.target_member
#print axioms Airbender.Bigint.Construction.timestamp_lookups
#print axioms Airbender.Bigint.Construction.source_holds
#print axioms Airbender.Compiler.NativeExtension.Bigint.source_of_equations
#print axioms Airbender.Compiler.NativeExtension.Bigint.native_of_equations
#print axioms Airbender.Bigint.Construction.native_scalar
#print axioms Airbender.Bigint.Construction.native
#print axioms Airbender.Bigint.Construction.Witness.native_row

#print axioms Airbender.NonVacuous.Blake2RoundSpan.RowInput.chaining_value
#print axioms Airbender.NonVacuous.Blake2RoundSpan.RowInput.lane_value
#print axioms Airbender.NonVacuous.Blake2RoundSpan.RowInput.message_value
#print axioms Airbender.NonVacuous.Blake2RoundSpan.assignment_products
#print axioms Airbender.NonVacuous.Blake2RoundSpan.assignment_selected_message
#print axioms Airbender.NonVacuous.Blake2RoundSpan.FlagsWitness.native_row

#print axioms Airbender.Compiler.NativePublicSetup.Completeness.unifiedInverse_right
#print axioms Airbender.Compiler.NativePublicSetup.Completeness.unified_fixed
#print axioms Airbender.Compiler.NativePublicSetup.Completeness.unified_decoder
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.source_fields
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.source_member
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.decoder_fields
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.tuples_member
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.arguments
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.row
#print axioms Airbender.Trace.Construction.ProgramImage.slot
#print axioms Airbender.Trace.Construction.ProgramImage.capacity
#print axioms Airbender.Trace.Construction.ProgramImage.address_mem
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.Witness.public_bound
#print axioms Airbender.Compiler.CPUWitnesses.Unified.Completeness.Witness.native_row

#print axioms Airbender.UnifiedReduced.Proth120.inline_trace_soundness
#print axioms Airbender.UnifiedReduced.Proth120.inline_trace_soundness_satisfiable
#print axioms Airbender.UnifiedReduced.Proth120.Inline.native
#print axioms Airbender.UnifiedReduced.Proth120.Inline.populate
#print axioms Airbender.UnifiedReduced.Proth120.InlineBoundaryConstruction.boundary
#print axioms Airbender.UnifiedReduced.Proth120.InlineSoundness.ram_zero
#print axioms Airbender.Trace.Construction.CellRow.complete_with_images
#print axioms Airbender.UnifiedReduced.Proth120.CompletenessWitness.admissible
#print axioms Airbender.UnifiedReduced.Proth120.CompletenessWitness.satisfiable

#print axioms Airbender.Compiler.WorkerCompleteness.bigint_complete

#print axioms Airbender.Compiler.WorkerCompleteness.bigint_complete_satisfiable

#print axioms Airbender.Compiler.WorkerCompleteness.blakeG_complete

#print axioms Airbender.Compiler.WorkerCompleteness.blakeG_complete_satisfiable

#print axioms Airbender.Compiler.WorkerCompleteness.blakeRound_complete

#print axioms Airbender.Compiler.WorkerCompleteness.blakeRound_complete_satisfiable

#print axioms Airbender.Compiler.WorkerCompleteness.Proofs.complete
#print axioms Airbender.Compiler.WorkerCompleteness.Proofs.witness

#print axioms Airbender.Compiler.WorkerCompleteness.Split.parity_complete

#print axioms Airbender.Compiler.WorkerCompleteness.Split.parity_complete_satisfiable

#print axioms Airbender.Compiler.WorkerCompleteness.Split.thetaRho_complete

#print axioms Airbender.Compiler.WorkerCompleteness.Split.thetaRho_complete_satisfiable

#print axioms Airbender.Compiler.WorkerCompleteness.Split.chi5_complete

#print axioms Airbender.Compiler.WorkerCompleteness.Split.chi5_complete_satisfiable

#print axioms Airbender.Compiler.WorkerCompleteness.SplitComplete.complete

#print axioms Airbender.Compiler.WorkerCompleteness.SplitWitnesses.witness

#print axioms Airbender.Compiler.WorkerCompleteness.Parity.native

#print axioms Airbender.Compiler.WorkerCompleteness.ThetaFull.native

#print axioms Airbender.Compiler.WorkerCompleteness.ChiFull.native

#print axioms Airbender.Compiler.WorkerCompleteness.GroupedClock.borrow_boolean

#print axioms Airbender.Compiler.WorkerCompleteness.SplitClocks.write_shape

#print axioms Airbender.Compiler.LegacyCompleteness.completeness

#print axioms Airbender.Compiler.LegacyCompleteness.completeness_satisfiable

#print axioms Airbender.Compiler.LegacyCompleteness.native

#print axioms Airbender.Compiler.LegacyCompleteness.effects

#print axioms Airbender.Compiler.LegacyCompleteness.reads

#print axioms Airbender.Compiler.LegacyCompleteness.addresses

#print axioms Airbender.Compiler.LegacyCompleteness.writes

#print axioms Airbender.Compiler.LegacyCompleteness.metadata

#print axioms Airbender.Compiler.NativeExtension.Keccak.source_of_equations

#print axioms Airbender.InitsTeardowns.Native.Completeness.completeness

#print axioms Airbender.InitsTeardowns.Native.Completeness.completeness_satisfiable

#print axioms Airbender.InitsTeardowns.Native.Completeness.native

#print axioms Airbender.InitsTeardowns.Native.Completeness.payload

#print axioms Airbender.InitsTeardowns.Native.Completeness.placement

#print axioms Airbender.InitsTeardowns.Native.Completeness.realizes

#print axioms Airbender.InitsTeardowns.Native.Completeness.token_image

#print axioms Airbender.Compiler.CPUCompleteness.addSub_arithmetic_complete

#print axioms Airbender.Compiler.CPUCompleteness.addSub_arithmetic_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.addSub_modular_complete

#print axioms Airbender.Compiler.CPUCompleteness.addSub_modular_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.addSub_input_complete

#print axioms Airbender.Compiler.CPUCompleteness.addSub_input_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.addSub_discard_complete

#print axioms Airbender.Compiler.CPUCompleteness.addSub_discard_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.addSub_caller_complete

#print axioms Airbender.Compiler.CPUCompleteness.addSub_caller_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.wordMemory_load_complete

#print axioms Airbender.Compiler.CPUCompleteness.wordMemory_load_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.wordMemory_store_complete

#print axioms Airbender.Compiler.CPUCompleteness.wordMemory_store_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.jumpBranchSlt_jump_complete

#print axioms Airbender.Compiler.CPUCompleteness.jumpBranchSlt_jump_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.jumpBranchSlt_branch_complete

#print axioms Airbender.Compiler.CPUCompleteness.jumpBranchSlt_branch_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.jumpBranchSlt_comparison_complete

#print axioms Airbender.Compiler.CPUCompleteness.jumpBranchSlt_comparison_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.shiftBinop_complete
#print axioms Airbender.Compiler.CPUCompleteness.shiftBinop_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.subwordMemory_complete
#print axioms Airbender.Compiler.CPUCompleteness.subwordMemory_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.mulDiv_complete
#print axioms Airbender.Compiler.CPUCompleteness.mulDiv_complete_satisfiable

#print axioms Airbender.Compiler.CPUCompleteness.MulDiv.Witness.zero_realizes

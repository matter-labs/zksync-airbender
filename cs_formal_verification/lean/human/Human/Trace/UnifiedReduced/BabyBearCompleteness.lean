module
public import Human.Trace.UnifiedReduced.BabyBearNativeTrace
public import Human.Helpers.UnifiedReduced.InstructionDomain
public import Human.Helpers.Delegation.ArchitecturalABI
public import Human.Helpers.Decoder.CanonicalProgram

@[expose] public section
namespace Airbender.UnifiedReduced.BabyBear
open Trace

def trackedCells : List Cell := registerCells ++ InitsTeardowns.windowCells InitsTeardowns.unifiedLayout (List.range 64)

structure Reset (initial : RV.State) : Prop where
  pc : initial.pc = 0
  registers : ∀ reg, initial.getReg reg = 0
  memory : ∀ address, initial.mem address = 0

def InstructionAllowed (before : RV.State) (instruction : RV.Instr) : Prop :=
  InstructionDomain.Allowed trackedCells before instruction ∨
    ∃ spec : ArchitecturalWorker.Spec, instruction = .delegate spec.kind ∧ spec.Admissible trackedCells before

structure ExecutionAdmissible (textWords : Nat) (initial : RV.State) (n : Nat) : Prop where
  reset : Reset initial
  textCapacity : textWords ≤ Compiler.NativePublicSetup.decoderCapacity
  fetchedText : ∀ k < n, ∀ before, RV.runAt RV.ROM_END k initial = some before → before.pc.toNat < 4*textWords
  capacity : 4+4*n < Trace.timestampBase*Trace.timestampBase
  rows : n ≤ 2 ^ InitsTeardowns.unifiedLayout.traceLog
  instructions : ∀ k < n, ∀ before, RV.runAt RV.ROM_END k initial = some before →
    ∃ instruction, RV.decode (RV.read before.rom before.pc 4) = some instruction ∧ InstructionAllowed before instruction

/-- For a fixed public text image, successful admissible executions commit every
    main witness before arbitrary shared challenges; only extension values depend on them. -/
def ExecutionCompletenessClaim : Prop :=
  ∀ textWords initial n after, ExecutionAdmissible textWords initial n → RV.runAt RV.ROM_END n initial = some after →
    ∃ native : UnifiedTrace babyBearModulus, ∃ main : NativeTraceCommitment native initial trackedCells,
      ∃ soundness : NativeSoundnessCommitment native initial trackedCells,
      main.program = CanonicalProgram.program initial textWords ∧
      (∀ (E : Type) [CommRing E] (challenges : Compiler.NativeMemory.Challenges E),
        main.Extends challenges ∧ soundness.toNativeTraceCommitment.Extends challenges) ∧
      native.rows.length = n ∧ native.terminal.word.toBitVec = after.pc ∧
      after.input = initial.input.drop (ExternalStream.count Machine.unifiedIsRead native.rows) ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ trackedCells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec

def ExecutionCompletenessSatisfiableClaim : Prop :=
  ∃ textWords initial n after, ExecutionAdmissible textWords initial n ∧ RV.runAt RV.ROM_END n initial = some after ∧
    initial.input ≠ [] ∧ n = 5 ∧ ∃ k < n, ∃ before middle address,
      RV.runAt RV.ROM_END k initial = some before ∧
      RV.decode (RV.read before.rom before.pc 4) = some (.delegate .bigint) ∧
      RV.stepAt RV.ROM_END before = some middle ∧ RV.read before.mem address 4 ≠ RV.read middle.mem address 4

end Airbender.UnifiedReduced.BabyBear

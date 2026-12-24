module
public import Human.Trace.UnifiedReduced.BabyBearCompleteness
public import Proven.Trace.Construction.UnifiedCycleInstructions
public import Proven.Trace.Construction.CellAdmissibility

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedMixedAdmissibility
open Arithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def operation : ArchitecturalWorker.BigintOperation → Bigint.Construction.Operation
  | .add => .add | .sub => .sub | .reverseSub => .reverseSub | .lowProduct => .lowProduct
  | .highProduct => .highProduct | .equal => .equal | .copy => .copy

theorem operation_index (op : ArchitecturalWorker.BigintOperation) : (operation op).index = op.index := by cases op <;> rfl

def specification : ArchitecturalWorker.Spec → WorkerDomain.Spec
  | .bigint op carry => .bigint (operation op) carry
  | .blakeG => .blakeG
  | .blakeRound round flags => .blakeRound round flags

theorem kind (spec : ArchitecturalWorker.Spec) : (specification spec).kind = spec.kind := by cases spec <;> rfl

theorem ram_word (bits : BitVec 32) (offset : Nat) :
    NonVacuous.Blake2GSpan.ramCell (Word.ofBitVec bits) offset = ArchitecturalWorker.ram bits offset := by
  unfold NonVacuous.Blake2GSpan.ramCell ArchitecturalWorker.ram Word.value Word.ofBitVec limbBase
  rw [Nat.mod_add_div]

theorem bigint_locations (before : RV.State) (op : ArchitecturalWorker.BigintOperation) (carry : Bool) :
    Bigint.Construction.MemoryFrame.locations (Bigint.Construction.MemoryFrame.config
      (CellInitial.initialImage before) (operation op) carry) =
      (ArchitecturalWorker.Spec.bigint op carry).locations before := by
  funext i
  simp only [Bigint.Construction.MemoryFrame.locations,Bigint.Construction.MemoryFrame.config,
    ArchitecturalWorker.Spec.locations,CellInitial.initialImage,Cell.readRV,Option.getD_some,ram_word]
  rfl

theorem g_locations (before : RV.State) :
    Blake2G.Construction.MemoryFrame.locations (Blake2G.Construction.MemoryFrame.config (CellInitial.initialImage before)) =
      ArchitecturalWorker.Spec.blakeG.locations before := by
  simp only [Blake2G.Construction.MemoryFrame.locations,Blake2G.Construction.MemoryFrame.config,
    NonVacuous.Blake2GSpan.RowInput.controls,ArchitecturalWorker.Spec.locations,ArchitecturalWorker.gControl,
    CellInitial.initialImage,Cell.readRV,Option.getD_some,ram_word]

theorem round_locations (before : RV.State) (round : Fin 10) (flags : Fin 8) :
    Blake2Round.Construction.MemoryFrame.locations (Blake2Round.Construction.MemoryFrame.config
      (CellInitial.initialImage before) round flags) =
      (ArchitecturalWorker.Spec.blakeRound round flags).locations before := by
  funext i
  simp only [Blake2Round.Construction.MemoryFrame.locations,Blake2Round.Construction.MemoryFrame.config,
    ArchitecturalWorker.Spec.locations,CellInitial.initialImage,Cell.readRV,Option.getD_some,ram_word]

theorem admissible (spec : ArchitecturalWorker.Spec) (cells : List Cell) (before : RV.State)
    (abi : spec.Admissible cells before) : (specification spec).Admissible cells before := by
  cases spec with
  | bigint op carry =>
    refine ⟨?_,abi.stateAligned,abi.messageAligned,?_,?_⟩
    · change Word.ofBitVec (before.getReg 12) = ⟨2^(operation op).index+64*carry.toNat,0⟩
      rw [operation_index]
      exact abi.control
    · rw [bigint_locations]; exact abi.distinct
    · rw [bigint_locations]; exact abi.covered
  | blakeG =>
    refine ⟨abi.control,abi.stateAligned,abi.messageAligned,?_,?_⟩
    · rw [g_locations]; exact abi.distinct
    · rw [g_locations]; exact abi.covered
  | blakeRound round flags =>
    refine ⟨abi.control,abi.stateAligned,abi.messageAligned,?_,?_⟩
    · rw [round_locations]; exact abi.distinct
    · rw [round_locations]; exact abi.covered

theorem instruction_allowed (before : RV.State) (instruction : RV.Instr)
    (allowed : BabyBear.InstructionAllowed before instruction) :
    ∃ spec : UnifiedCycle.Instruction, spec.instruction = instruction ∧ spec.Covered BabyBear.trackedCells before := by
  rcases allowed with ordinary | worker
  · obtain ⟨spec,same,covered⟩ := CellRow.instruction_allowed BabyBear.trackedCells before instruction ordinary
    exact ⟨.ordinary spec,same,covered⟩
  · obtain ⟨spec,rfl,abi⟩ := worker
    refine ⟨.call (specification spec),?_,admissible spec _ before abi⟩
    change RV.Instr.delegate (specification spec).kind = .delegate spec.kind
    rw [kind]

end Airbender.Trace.Construction.UnifiedMixedAdmissibility

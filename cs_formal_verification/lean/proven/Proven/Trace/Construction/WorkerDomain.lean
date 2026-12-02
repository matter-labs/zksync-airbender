module
public import Proven.Bigint.Construction.Invocation
public import Proven.Blake2G.Construction.Invocation
public import Proven.Blake2Round.Construction.Invocation
public import Proven.Trace.Construction.CellInitial

@[expose] public section
namespace Airbender.Trace.Construction.WorkerDomain
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

inductive Spec where
  | bigint (operation : Bigint.Construction.Operation) (carry : Bool)
  | blakeG
  | blakeRound (round : Fin 10) (flags : Fin 8)

def Spec.kind : Spec → RV.DelegationKind
  | .bigint .. => .bigint
  | .blakeG => .blakeG
  | .blakeRound .. => .blakeRound

/-- Pure architectural ABI conditions. The image here is only a read view of
    the given RV state; it contains no native assignment or history premise. -/
def Spec.Admissible (spec : Spec) (cells : List Cell) (before : RV.State) : Prop :=
  let image := CellInitial.initialImage before
  match spec with
  | .bigint operation carry =>
    Word.ofBitVec (image (.register 12)).2 = ⟨Bigint.Construction.MemoryFrame.control operation carry,0⟩ ∧
    (image (.register 10)).2.toNat%32 = 0 ∧ (image (.register 11)).2.toNat%32 = 0 ∧
    ((List.finRange 19).map (Bigint.Construction.MemoryFrame.locations (Bigint.Construction.MemoryFrame.config image operation carry))).Nodup ∧
    ∀ i, Bigint.Construction.MemoryFrame.locations (Bigint.Construction.MemoryFrame.config image operation carry) i ∈ cells
  | .blakeG =>
    (image (.register 12)).2.toNat < 256 ∧
    (image (.register 10)).2.toNat%64 = 0 ∧ (image (.register 11)).2.toNat%64 = 0 ∧
    ((List.finRange 9).map (Blake2G.Construction.MemoryFrame.locations (Blake2G.Construction.MemoryFrame.config image))).Nodup ∧
    ∀ i, Blake2G.Construction.MemoryFrame.locations (Blake2G.Construction.MemoryFrame.config image) i ∈ cells
  | .blakeRound round flags =>
    Word.ofBitVec (image (.register 12)).2 = ⟨0,flags.val+8*2^round.val⟩ ∧
    (image (.register 10)).2.toNat%128 = 0 ∧ (image (.register 11)).2.toNat%64 = 0 ∧
    ((List.finRange 43).map (Blake2Round.Construction.MemoryFrame.locations (Blake2Round.Construction.MemoryFrame.config image round flags))).Nodup ∧
    ∀ i, Blake2Round.Construction.MemoryFrame.locations (Blake2Round.Construction.MemoryFrame.config image round flags) i ∈ cells

theorem register_image (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (consistent : CellUpdate.Consistent cells before image) (registers : ∀ reg, Cell.register reg ∈ cells) (reg : RV.Reg) :
    (image (.register reg)).2 = (CellInitial.initialImage before (.register reg)).2 := by
  have read := consistent (.register reg) (registers reg)
  change some (before.getReg reg) = some (image (.register reg)).2 at read
  exact (Option.some.inj read).symm

noncomputable def Spec.invocation (spec : Spec) (cells : List Cell) (before after : RV.State) (image : TimedMemory.Image) (time : Nat)
    (abi : spec.Admissible cells before)
    (consistent : CellUpdate.Consistent cells before image) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (registers : ∀ reg, Cell.register reg ∈ cells)
    (history : TimedMemory.Before image time) (aligned : time%4 = 0) (fits : time+4 < 524288*524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate spec.kind))
    (stepped : RV.stepAt RV.ROM_END before = some after) : WorkerInvocation.Certificate cells before after image time := by
  have x10 := register_image cells before image consistent registers 10
  have x11 := register_image cells before image consistent registers 11
  have x12 := register_image cells before image consistent registers 12
  cases spec with
  | bigint operation carry =>
    obtain ⟨control,stateAligned,messageAligned,distinct,covered⟩ := abi
    have same : Bigint.Construction.MemoryFrame.config image operation carry =
        Bigint.Construction.MemoryFrame.config (CellInitial.initialImage before) operation carry := by
      unfold Bigint.Construction.MemoryFrame.config
      rw [register_image cells before image consistent registers (10#5),
        register_image cells before image consistent registers (11#5)]
    apply Bigint.Construction.MemoryFrame.invocation cells before after image time operation carry
      (by rw [x12]; exact control) (by rw [x10]; exact stateAligned) (by rw [x11]; exact messageAligned)
      (by rw [same]; exact distinct) (by rw [same]; exact covered)
      consistent cellsAligned history aligned fits fetched stepped
  | blakeG =>
    obtain ⟨control,stateAligned,messageAligned,distinct,covered⟩ := abi
    have same : Blake2G.Construction.MemoryFrame.config image =
        Blake2G.Construction.MemoryFrame.config (CellInitial.initialImage before) := by
      unfold Blake2G.Construction.MemoryFrame.config
      rw [x10,x11,x12]
    apply Blake2G.Construction.MemoryFrame.invocation cells before after image time
      (by rw [x12]; exact control) (by rw [x10]; exact stateAligned) (by rw [x11]; exact messageAligned)
      (by rw [same]; exact distinct) (by rw [same]; exact covered)
      consistent cellsAligned history aligned fits fetched stepped
  | blakeRound round flags =>
    obtain ⟨control,stateAligned,messageAligned,distinct,covered⟩ := abi
    have same : Blake2Round.Construction.MemoryFrame.config image round flags =
        Blake2Round.Construction.MemoryFrame.config (CellInitial.initialImage before) round flags := by
      unfold Blake2Round.Construction.MemoryFrame.config
      rw [x10,x11]
    apply Blake2Round.Construction.MemoryFrame.invocation cells before after image time round flags
      (by rw [x12]; exact control) (by rw [x10]; exact stateAligned) (by rw [x11]; exact messageAligned)
      (by rw [same]; exact distinct) (by rw [same]; exact covered)
      consistent cellsAligned history aligned fits fetched stepped

theorem Spec.invocation_kind (spec : Spec) (cells : List Cell) (before after : RV.State) (image : TimedMemory.Image) (time : Nat)
    (abi : spec.Admissible cells before)
    (consistent : CellUpdate.Consistent cells before image) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (registers : ∀ reg, Cell.register reg ∈ cells)
    (history : TimedMemory.Before image time) (aligned : time%4 = 0) (fits : time+4 < 524288*524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate spec.kind))
    (stepped : RV.stepAt RV.ROM_END before = some after) :
    (spec.invocation cells before after image time abi consistent cellsAligned registers history aligned fits fetched stepped).kind = spec.kind := by
  cases spec <;> rfl

end Airbender.Trace.Construction.WorkerDomain

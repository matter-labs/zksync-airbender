module
public import Proven.Blake2G.Construction.MemoryBinding
public import Proven.Trace.Construction.WorkerInvocation

@[expose] public section
namespace Airbender.Blake2G.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Successful architectural execution constructs a participating native worker,
    its real port schedule and its complete invocation request. -/
noncomputable def invocation (cells : List Cell) (before after : RV.State) (image : TimedMemory.Image) (time : Nat)
    (control : (image (.register 12)).2.toNat < 256)
    (stateAligned : (image (.register 10)).2.toNat%64 = 0)
    (messageAligned : (image (.register 11)).2.toNat%64 = 0)
    (distinct : ((List.finRange 9).map (locations (config image))).Nodup)
    (covered : ∀ i, locations (config image) i ∈ cells)
    (consistent : CellUpdate.Consistent cells before image) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time) (aligned : time%4 = 0) (fits : time+4 < 524288*524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate .blakeG))
    (stepped : RV.stepAt RV.ROM_END before = some after) :
    WorkerInvocation.Certificate cells before after image time := by
  have invocationAligned : (time+1)%4 = 1 := by omega
  have invocationFits : (time+1)+2 < 524288*524288 := by omega
  have previous : TimedMemory.Before image (time+1) := by intro cell; have old := history cell; omega
  let valid := input_valid image (time+1) control stateAligned messageAligned invocationAligned invocationFits previous
  let foot := footprint image (time+1) valid distinct
  have equations := holds (input image (time+1)) valid
  have bounds := Blake2G.Proofs.memory_write_rule (by decide) (by decide) equations foot.all_reads_bounded
  have actual := executes image (time+1) cells before control stateAligned messageAligned
    invocationAligned invocationFits previous distinct consistent cellsAligned covered
  refine {
    kind := .blakeG
    admitted := by decide
    noKeccak := by intro equal; cases equal
    native := Construction.native (input image (time+1)) valid
    row := ⟨.blakeG,Construction.assignment (input image (time+1))⟩
    standard := rfl
    footprint := foot
    covered := covered
    bounded := fun i => bounds _ (Array.getElem_mem i.isLt)
    clock := fun i => (write_clock (input image (time+1)) valid i).trans rfl
    fulfillment := rfl
    agreement := ?_ }
  apply WorkerInvocation.agreement_of_calls .blakeG before after _ fetched stepped
  simpa only [Nat.add_assoc] using actual

end Airbender.Blake2G.Construction.MemoryFrame

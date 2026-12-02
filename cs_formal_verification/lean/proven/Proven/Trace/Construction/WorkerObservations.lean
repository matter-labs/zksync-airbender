module
public import Proven.Trace.Construction.WorkerSchedule

@[expose] public section
namespace Airbender.Trace.Construction.WorkerSchedule
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

variable {row : Delegation.Row babyBearModulus} {image : TimedMemory.Image}

theorem ReadFootprint.read_word (foot : ReadFootprint row image) (i : Fin row.ports.size) :
    memoryWord (row.ports[i].readCode row.assignment) = (image (foot.locations i)).2 := by
  have actual := congrArg (fun entry : MemoryToken babyBearModulus => entry.word.toBitVec) (foot.reads i)
  change memoryWord (row.ports[i].readCode row.assignment) =
    (token (TimedMemory.nativeImage image) (foot.locations i)).word.toBitVec at actual
  have encoded : (token (TimedMemory.nativeImage (p := babyBearModulus) image) (foot.locations i)).word =
      Word.ofBitVec (image (foot.locations i)).2 := by
    simp only [token,TimedMemory.nativeImage,MemoryToken.word,Nat.unpair_pair]
  rw [encoded] at actual
  simpa only [Word.ofBitVec_roundtrip] using actual

theorem ReadFootprint.all_reads_bounded (foot : ReadFootprint row image) :
    ∀ port ∈ row.ports, (readToken row.assignment port).word.Bounded := by
  intro port member
  obtain ⟨i,bound,rfl⟩ := Array.mem_iff_getElem.mp member
  exact foot.reads_bounded ⟨i,bound⟩

theorem ReadFootprint.history (foot : ReadFootprint row image) (time : Nat) (cells : List Cell) (before : RV.State)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, foot.locations i ∈ cells) :
    RVHistory cells (ScheduledWrites.events image (foot.writes time)).reverse before
        (ScheduledWrites.execute before (foot.writes time)) ∧
      CellUpdate.Consistent cells (ScheduledWrites.execute before (foot.writes time)) (TimedMemory.finish image (foot.writes time)) := by
  apply ScheduledWrites.history cells before image (foot.writes time) consistent aligned
  · intro write member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact covered i
  · intro write member zero
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact (foot.nonzero i zero).elim

/-- Every native port observes the actual before and computed after state. -/
theorem ReadFootprint.port_observations (foot : ReadFootprint row image) (time : Nat) (cells : List Cell) (before : RV.State)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, foot.locations i ∈ cells) (i : Fin row.ports.size) :
    ∃ cell ∈ cells, cell.addressCode = row.ports[i].address.code row.assignment ∧
      cell.readRV before = some (memoryWord (row.ports[i].readCode row.assignment)) ∧
      cell.readRV (ScheduledWrites.execute before (foot.writes time)) = some (memoryWord (row.ports[i].writeCode row.assignment)) := by
  refine ⟨foot.locations i,covered i,(congrArg MemoryToken.address (foot.reads i)).symm,?_,?_⟩
  · rw [foot.read_word i]
    exact consistent _ (covered i)
  · have actual := (foot.history time cells before consistent aligned covered).2 (foot.locations i) (covered i)
    have written := congrArg Prod.snd (IndependentWrites.final_contents image (foot.writes time) (foot.writes_distinct time)
      ⟨foot.locations i,time,output row i⟩ (foot.write_member time i))
    rw [written] at actual
    exact actual

theorem ReadFootprint.all_ports (foot : ReadFootprint row image) (time : Nat) (cells : List Cell) (before : RV.State)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, foot.locations i ∈ cells) :
    ∀ port ∈ row.ports, ∃ cell ∈ cells, cell.addressCode = port.address.code row.assignment ∧
      cell.readRV before = some (memoryWord (port.readCode row.assignment)) ∧
      cell.readRV (ScheduledWrites.execute before (foot.writes time)) = some (memoryWord (port.writeCode row.assignment)) := by
  intro port member
  obtain ⟨i,bound,rfl⟩ := Array.mem_iff_getElem.mp member
  exact foot.port_observations time cells before consistent aligned covered ⟨i,bound⟩

/-- ABI location uniqueness gives the exact natural address uniqueness used by
    the existing local worker execution theorems. -/
theorem ReadFootprint.address_unique (foot : ReadFootprint row image) :
    (row.memorySteps.map fun edge => edge.1.address).Nodup := by
  have same : (row.memorySteps.map fun edge => edge.1.address) =
      ((List.finRange row.ports.size).map foot.locations).map Cell.addressCode := by
    change (row.ports.toList.map (fun port => (readToken row.assignment port,row.writeToken port))).map _ = _
    rw [enumerate_ports]
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i member
    exact congrArg MemoryToken.address (foot.reads i)
  rw [same]
  exact foot.distinct.map (fun _ _ same => Trace.Proofs.cell_address_injective same)

/-- Native timestamp/value transfers carry precisely the constructed RV history. -/
theorem ReadFootprint.native_history (foot : ReadFootprint row image) (time : Nat) (cells : List Cell) (before : RV.State)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, foot.locations i ∈ cells) (fits : time < 524288*524288)
    (clock : ∀ i : Fin row.ports.size, (row.writeToken row.ports[i]).time = Clock.encode time)
    (bounded : ∀ i : Fin row.ports.size, (row.writeToken row.ports[i]).word.Bounded) :
    RVHistory cells (row.memorySteps.map transferEvent).reverse before (ScheduledWrites.execute before (foot.writes time)) := by
  rw [foot.memory_steps time clock bounded,ScheduledWrites.native_events]
  · exact (foot.history time cells before consistent aligned covered).1
  · intro write member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact fits

end Airbender.Trace.Construction.WorkerSchedule

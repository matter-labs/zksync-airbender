module
public import Proven.Trace.Construction.IndependentWrites
public import Proven.Delegation.RVCallHistory

@[expose] public section
namespace Airbender.Trace.Construction.WorkerSchedule
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal data computed from worker operands, ABI locations and the current
    image. No public completeness statement assumes these native bindings. -/
structure ReadFootprint (row : Delegation.Row babyBearModulus) (image : TimedMemory.Image) where
  locations : Fin row.ports.size → Cell
  distinct : ((List.finRange row.ports.size).map locations).Nodup
  nonzero : ∀ i, locations i ≠ .register 0
  reads : ∀ i, readToken row.assignment row.ports[i] = token (TimedMemory.nativeImage image) (locations i)

variable {row : Delegation.Row babyBearModulus} {image : TimedMemory.Image}

def output (row : Delegation.Row babyBearModulus) (i : Fin row.ports.size) : BitVec 32 :=
  (row.writeToken row.ports[i]).word.toBitVec

def ReadFootprint.writes (foot : ReadFootprint row image) (time : Nat) : List TimedMemory.Write :=
  (List.finRange row.ports.size).map fun i => ⟨foot.locations i,time,output row i⟩

theorem ReadFootprint.writes_distinct (foot : ReadFootprint row image) (time : Nat) :
    ((foot.writes time).map TimedMemory.Write.cell).Nodup := by
  simpa only [ReadFootprint.writes,List.map_map,Function.comp_def] using foot.distinct

theorem ReadFootprint.write_member (foot : ReadFootprint row image) (time : Nat) (i : Fin row.ports.size) :
    (⟨foot.locations i,time,output row i⟩ : TimedMemory.Write) ∈ foot.writes time :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem token_code {p : Nat} (entry : MemoryToken p) (bounded : entry.word.Bounded) :
    Registers.code entry.word.toBitVec = entry.value := by
  unfold Registers.code
  rw [Delegation.Proofs.word_of_toBitVec bounded]
  exact Nat.pair_unpair entry.value

theorem ReadFootprint.reads_bounded (foot : ReadFootprint row image) (i : Fin row.ports.size) :
    (readToken row.assignment row.ports[i]).word.Bounded := by
  rw [foot.reads i]
  simpa only [token,TimedMemory.nativeImage,MemoryToken.word,Nat.unpair_pair] using Word.ofBitVec_bound (image (foot.locations i)).2

theorem enumerate_ports (ports : Array MemoryPort) :
    ports.toList = (List.finRange ports.size).map (fun i => ports[i]) := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

/-- Exact native worker transfers are the scheduled writes at their computed
    locations. Bounded words retain their full natural value codes. -/
theorem ReadFootprint.memory_steps (foot : ReadFootprint row image) (time : Nat)
    (clock : ∀ i : Fin row.ports.size, (row.writeToken row.ports[i]).time = Clock.encode time)
    (bounded : ∀ i : Fin row.ports.size, (row.writeToken row.ports[i]).word.Bounded) :
    row.memorySteps = Construction.edges (TimedMemory.nativeImage image)
      ((foot.writes time).map TimedMemory.Write.native) := by
  rw [IndependentWrites.timed_edges_snapshot image (foot.writes time) (foot.writes_distinct time)]
  change row.ports.toList.map (fun port => (readToken row.assignment port,row.writeToken port)) = _
  rw [enumerate_ports,List.map_map]
  simp only [ReadFootprint.writes,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i member
  apply Prod.ext
  · exact foot.reads i
  · have address : (row.writeToken row.ports[i]).address = (foot.locations i).addressCode :=
      congrArg MemoryToken.address (foot.reads i)
    have value := token_code (row.writeToken row.ports[i]) (bounded i)
    calc
      row.writeToken row.ports[i] = ⟨(row.writeToken row.ports[i]).address,
        (row.writeToken row.ports[i]).time,(row.writeToken row.ports[i]).value⟩ := rfl
      _ = _ := by rw [address,clock i,← value]; rfl

end Airbender.Trace.Construction.WorkerSchedule

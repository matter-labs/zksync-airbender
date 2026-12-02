module
public import Proven.Trace.Construction.UnifiedCycleState

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedCycle
open Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

variable {cells : List Cell} {before after : RV.State} {image : TimedMemory.Image} {time : Nat}

theorem Certificate.worker_rows (cert : Certificate cells before after image time) :
    cert.workers.filterMap (·.standardRow) = cert.workerRows := by
  cases cert with
  | ordinary => rfl
  | call cert => simp only [Certificate.workers,Certificate.workerRows,List.filterMap_cons,cert.standard,List.filterMap_nil]

theorem no_split (cert : WorkerInvocation.Certificate cells before after image time) :
    cert.native.splitRow = none := by
  have standard := cert.standard
  cases family : cert.native.family <;>
    simp only [WorkerRowCertificate.standardRow,WorkerRowCertificate.splitRow,family] at standard ⊢
  all_goals cases standard

theorem Certificate.split_rows (cert : Certificate cells before after image time) :
    cert.workers.filterMap (·.splitRow) = [] := by
  cases cert with
  | ordinary => rfl
  | call cert => simp only [Certificate.workers,List.filterMap_cons,no_split cert,List.filterMap_nil]

theorem ordinary_cpu_steps (cert : FieldRow.Certificate .babyBear cells before after image time) :
    cpuSteps cert.row = cert.row.memorySteps := by
  unfold cpuSteps Caller.machinePorts
  rw [ite_eq_right (show ¬Caller.Selected cert.row.assignment by
    change cert.assignment 18 ≠ 1
    rw [cert.noRequest]
    decide)]
  rfl

theorem caller_cpu_steps (cert : WorkerInvocation.Certificate cells before after image time) :
    cpuSteps (CallerCycle.row cert) = Caller.Construction.architecturalSteps before image time cert.kind := by
  unfold cpuSteps Caller.machinePorts
  rw [ite_eq_left (show Caller.Selected (CallerCycle.row cert).assignment from rfl)]
  rfl

/-- The two physical caller ports and all native worker ports are exactly a
    permutation of the constructed per-cell updates. -/
theorem Certificate.transfers (cert : Certificate cells before after image time) (aligned : time%4 = 0) :
    (cpuSteps cert.row ++ cert.workerRows.flatMap Delegation.Row.memorySteps).Perm
      (Construction.edges (TimedMemory.nativeImage image) (cert.writes.map TimedMemory.Write.native)) := by
  cases cert with
  | ordinary cert =>
    change (cpuSteps cert.row ++ []).Perm _
    rw [List.append_nil,ordinary_cpu_steps cert,cert.memory_steps aligned]
    exact List.Perm.refl _
  | call cert fetched history pcFits aligned fits zero =>
    change (cpuSteps (CallerCycle.row cert) ++ [cert.row].flatMap Delegation.Row.memorySteps).Perm
      (Construction.edges (TimedMemory.nativeImage image) ((CallerCycle.writes cert).map TimedMemory.Write.native))
    rw [caller_cpu_steps,CallerCycle.memory_steps cert zero aligned]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact List.perm_append_comm

theorem Certificate.writes_covered (cert : Certificate cells before after image time)
    (registerZero : Cell.register 0 ∈ cells) : ∀ write ∈ cert.writes, write.cell ∈ cells := by
  cases cert with
  | ordinary cert =>
    intro write member
    simp only [Certificate.writes,FieldRow.Certificate.writes,CellSchedule.writes,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact cert.inside 0
    · exact cert.inside 1
    · exact cert.inside 2
  | call cert => exact CallerCycle.writes_covered cert registerZero

theorem Certificate.memory (cert : Certificate cells before after image time) (distinct : cells.Nodup)
    (registerZero : Cell.register 0 ∈ cells) (aligned : time%4 = 0) :
    let steps := cpuSteps cert.row ++ cert.workerRows.flatMap Delegation.Row.memorySteps
    (cells.map (token (TimedMemory.nativeImage image)) ++ steps.map Prod.snd).Perm
      (cells.map (token (TimedMemory.nativeImage cert.nextImage)) ++ steps.map Prod.fst) := by
  have constructed := TimedMemory.native_permutation (p := babyBearModulus) cells distinct image cert.writes
    (cert.writes_covered registerZero)
  have transfers := cert.transfers aligned
  rw [List.perm_iff_count] at constructed ⊢
  intro value
  have actual := constructed value
  have writeCounts := (List.perm_iff_count.mp (transfers.map Prod.snd)) value
  have readCounts := (List.perm_iff_count.mp (transfers.map Prod.fst)) value
  simp only [List.count_append,Certificate.nextImage] at actual ⊢
  omega

theorem Certificate.requests (cert : Certificate cells before after image time) (aligned : time%4 = 0) :
    calls cert.row = cert.workerRows.map Delegation.Requests.fulfillment := by
  cases cert with
  | ordinary cert =>
    change calls cert.row = []
    unfold calls
    rw [ite_eq_right (show ¬Caller.Selected cert.row.assignment by
      change cert.assignment 18 ≠ 1
      rw [cert.noRequest]
      decide)]
  | call cert =>
    change calls (CallerCycle.row cert) = [cert.row].map Delegation.Requests.fulfillment
    unfold calls
    rw [ite_eq_left (show Caller.Selected (CallerCycle.row cert).assignment from rfl)]
    exact congrArg List.singleton (CallerCycle.request cert aligned)

end Airbender.Trace.Construction.UnifiedCycle

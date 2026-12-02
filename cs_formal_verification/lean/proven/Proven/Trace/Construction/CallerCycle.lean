module
public import Proven.Trace.Construction.WorkerInvocation
public import Proven.UnifiedReduced.Caller.Construction.Memory
public import Proven.UnifiedReduced.Caller.Construction.Native

@[expose] public section
namespace Airbender.Trace.Construction.CallerCycle
open Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

variable {cells : List Cell} {before after : RV.State} {image : TimedMemory.Image} {time : Nat}

def row (cert : WorkerInvocation.Certificate cells before after image time) : Row babyBearModulus UnifiedFamily :=
  ⟨.machine,Caller.Construction.logical before image time cert.kind⟩

def writes (cert : WorkerInvocation.Certificate cells before after image time) : List TimedMemory.Write :=
  cert.writes ++ Caller.Construction.writes time

def nextImage (cert : WorkerInvocation.Certificate cells before after image time) : TimedMemory.Image :=
  TimedMemory.finish image (writes cert)

theorem zero_unchanged (cert : WorkerInvocation.Certificate cells before after image time) :
    cert.nextImage (.register 0) = image (.register 0) := by
  apply IndependentWrites.finish_unchanged image cert.writes (.register 0)
  intro write member equal
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  exact cert.footprint.nonzero i equal.symm

theorem logical_image (before : RV.State) (left right : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind)
    (same : left (.register 0) = right (.register 0)) :
    Caller.Construction.logical before left time kind = Caller.Construction.logical before right time kind := by
  unfold Caller.Construction.logical Caller.Construction.parameters Caller.Construction.previous
  rw [same]

theorem native_edges_append {p : Nat} (image : Image p) (first rest : List (Write p)) :
    Construction.edges image (first++rest) = Construction.edges image first ++
      Construction.edges (Construction.finish image first) rest := by
  induction first generalizing image with
  | nil => rfl
  | cons head tail ih => simp only [List.cons_append,Construction.edges,Construction.finish,ih]

theorem memory_steps (cert : WorkerInvocation.Certificate cells before after image time)
    (zero : (image (.register 0)).2 = 0) (aligned : time%4 = 0) :
    Construction.edges (TimedMemory.nativeImage image) ((writes cert).map TimedMemory.Write.native) =
      cert.row.memorySteps ++ Caller.Construction.architecturalSteps before image time cert.kind := by
  have cpu := Caller.Construction.memory_steps before cert.nextImage time cert.kind
    (by rw [zero_unchanged cert]; exact zero) aligned
  have same := logical_image before cert.nextImage image time cert.kind (zero_unchanged cert)
  unfold Caller.Construction.architecturalSteps at cpu
  rw [same] at cpu
  simp only [writes,List.map_append,native_edges_append,TimedMemory.native_finish,
    ← cert.memory_steps]
  exact congrArg (List.append cert.row.memorySteps) cpu.symm

theorem writes_covered (cert : WorkerInvocation.Certificate cells before after image time)
    (registerZero : Cell.register 0 ∈ cells) : ∀ write ∈ writes cert, write.cell ∈ cells := by
  intro write member
  rcases List.mem_append.mp member with worker | cpu
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp worker
    exact cert.covered i
  · simp only [Caller.Construction.writes,List.mem_cons,List.not_mem_nil,or_false] at cpu
    rcases cpu with rfl | rfl <;> exact registerZero

theorem writes_zero (cert : WorkerInvocation.Certificate cells before after image time) :
    ∀ write ∈ writes cert, write.cell = .register 0 → write.value = 0 := by
  intro write member zero
  rcases List.mem_append.mp member with worker | cpu
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp worker
    exact (cert.footprint.nonzero i zero).elim
  · simp only [Caller.Construction.writes,List.mem_cons,List.not_mem_nil,or_false] at cpu
    rcases cpu with rfl | rfl <;> rfl

theorem zero_update (state : RV.State) : CellUpdate.update state (.register 0) 0 = state := by
  simp [CellUpdate.update,Cell.readRV,RV.State.getReg]

theorem execute_append (before : RV.State) (first rest : List TimedMemory.Write) :
    ScheduledWrites.execute before (first++rest) = ScheduledWrites.execute (ScheduledWrites.execute before first) rest := by
  induction first generalizing before with
  | nil => rfl
  | cons head tail ih => simp only [List.cons_append,ScheduledWrites.execute,ih]

theorem execute_cpu (before : RV.State) (time : Nat) :
    ScheduledWrites.execute before (Caller.Construction.writes time) = before := by
  simp only [Caller.Construction.writes,ScheduledWrites.execute,zero_update]

theorem consistent_next (cert : WorkerInvocation.Certificate cells before after image time)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (registerZero : Cell.register 0 ∈ cells) : CellUpdate.Consistent cells after (nextImage cert) := by
  have actual := (ScheduledWrites.history cells before image (writes cert) consistent aligned
    (writes_covered cert registerZero) (writes_zero cert)).2
  simp only [writes,execute_append,execute_cpu] at actual
  intro cell member
  rw [Proofs.readRV_congr_same cert.agreement,CellUpdate.read_pc]
  exact actual cell member

theorem before_next (cert : WorkerInvocation.Certificate cells before after image time)
    (previous : TimedMemory.Before image time) : TimedMemory.Before (nextImage cert) (time+4) := by
  apply WorkerInvocation.finish_before image (writes cert) (time+4)
  · intro cell; have old := previous cell; omega
  · intro write member
    rcases List.mem_append.mp member with worker | cpu
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp worker
      change time+3 < time+4
      omega
    · simp only [Caller.Construction.writes,List.mem_cons,List.not_mem_nil,or_false] at cpu
      rcases cpu with rfl | rfl <;> dsimp <;> omega

theorem request (cert : WorkerInvocation.Certificate cells before after image time) (aligned : time%4 = 0) :
    Caller.request (row cert).assignment = Delegation.Requests.fulfillment cert.row :=
  (Caller.Construction.request before image time cert.kind aligned).trans cert.fulfillment.symm

end Airbender.Trace.Construction.CallerCycle

module
public import Proven.Trace.Construction.CellHistory
public import Proven.Trace.Construction.TimedMemory
public import Proven.Trace.Construction.RegisterTokens
public import Proven.Trace.RVHistory

@[expose] public section
namespace Airbender.Trace.Construction.ScheduledWrites
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def execute (before : RV.State) : List TimedMemory.Write → RV.State
  | [] => before
  | write :: rest => execute (CellUpdate.update before write.cell write.value) rest

/-- The native event convention shifts every architectural access by one. -/
def events (image : TimedMemory.Image) : List TimedMemory.Write → List MemoryAccess
  | [] => []
  | write :: rest => CellHistory.event (write.time+1) write.cell (image write.cell).2 write.value ::
      events (write.apply image) rest

theorem consistent_step (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (write : TimedMemory.Write) (consistent : CellUpdate.Consistent cells before image)
    (inside : write.cell ∈ cells) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (zero : write.cell = .register 0 → write.value = 0) :
    CellUpdate.Consistent cells (CellUpdate.update before write.cell write.value) (write.apply image) := by
  intro cell member
  have actual := CellUpdate.consistent_update cells before image write.cell write.value consistent inside aligned zero cell member
  by_cases same : cell = write.cell <;> simpa [TimedMemory.Write.apply,same] using actual

theorem one_history (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (write : TimedMemory.Write) (consistent : CellUpdate.Consistent cells before image) (inside : write.cell ∈ cells) :
    RVHistory cells [CellHistory.event (write.time+1) write.cell (image write.cell).2 write.value]
      before (CellUpdate.update before write.cell write.value) := by
  apply RVHistory.cons (cell := write.cell) (middle := before) (.nil before) inside rfl
  · simpa only [CellHistory.event,Registers.decode_code] using consistent write.cell inside
  · simpa only [CellHistory.event,Registers.decode_code] using CellUpdate.applies before write.cell write.value

/-- Execute an arbitrary tracked CPU/worker footprint and construct its actual
    RV history and final-image invariant. Aliases are processed in schedule order. -/
theorem history (cells : List Cell) (before : RV.State) (image : TimedMemory.Image) (writes : List TimedMemory.Write)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (inside : ∀ write ∈ writes, write.cell ∈ cells)
    (zero : ∀ write ∈ writes, write.cell = .register 0 → write.value = 0) :
    RVHistory cells (events image writes).reverse before (execute before writes) ∧
      CellUpdate.Consistent cells (execute before writes) (TimedMemory.finish image writes) := by
  induction writes generalizing before image with
  | nil => exact ⟨.nil before,consistent⟩
  | cons write rest ih =>
    have next := consistent_step cells before image write consistent (inside write List.mem_cons_self) aligned
      (zero write List.mem_cons_self)
    obtain ⟨tail,final⟩ := ih (CellUpdate.update before write.cell write.value) (write.apply image) next
      (fun w member => inside w (List.mem_cons_of_mem _ member))
      (fun w member => zero w (List.mem_cons_of_mem _ member))
    refine ⟨?_,final⟩
    have joined := Trace.Proofs.rv_history_append.mpr
      ⟨CellUpdate.update before write.cell write.value,
        one_history cells before image write consistent (inside write List.mem_cons_self),tail⟩
    simpa only [events,execute,List.reverse_cons] using joined

theorem pc (before : RV.State) (writes : List TimedMemory.Write) : (execute before writes).pc = before.pc := by
  induction writes generalizing before with
  | nil => rfl
  | cons write rest ih => exact (ih _).trans (CellUpdate.pc before write.cell write.value)

theorem rom (before : RV.State) (writes : List TimedMemory.Write) : (execute before writes).rom = before.rom := by
  induction writes generalizing before with
  | nil => rfl
  | cons write rest ih => exact (ih _).trans (CellUpdate.rom before write.cell write.value)

theorem input (before : RV.State) (writes : List TimedMemory.Write) : (execute before writes).input = before.input := by
  induction writes generalizing before with
  | nil => rfl
  | cons write rest ih => exact (ih _).trans (CellUpdate.input before write.cell write.value)

/-- A bounded scheduled access has exactly the source event's timestamp and values. -/
theorem edge_event {p : Nat} [CircuitField p] (write : TimedMemory.Write) (image : TimedMemory.Image)
    (fits : write.time < 524288*524288) :
    transferEvent ((write.native (p := p)).edge (TimedMemory.nativeImage image)) =
      CellHistory.event (write.time+1) write.cell (image write.cell).2 write.value := by
  rw [RegisterTokens.edge_encoding]
  change ((timeOfPair (Clock.encode (p := p) write.time)).value+1,write.cell.addressCode,
    Registers.code (image write.cell).2,Registers.code write.value) = _
  rw [Clock.decode_encode write.time fits]
  change (write.time%524288+524288*(write.time/524288)+1,write.cell.addressCode,
    Registers.code (image write.cell).2,Registers.code write.value) = _
  rw [Nat.mod_add_div]
  rfl

/-- The entire native transfer list equals the constructed chronological events. -/
theorem native_events {p : Nat} [CircuitField p] (image : TimedMemory.Image) (writes : List TimedMemory.Write)
    (fits : ∀ write ∈ writes, write.time < 524288*524288) :
    (Construction.edges (TimedMemory.nativeImage (p := p) image) (writes.map TimedMemory.Write.native)).map transferEvent =
      events image writes := by
  induction writes generalizing image with
  | nil => rfl
  | cons write rest ih =>
    simp only [List.map_cons,Construction.edges,events,edge_event write image (fits write List.mem_cons_self),
      ← TimedMemory.native_update]
    rw [ih (write.apply image) (fun w member => fits w (List.mem_cons_of_mem _ member))]

end Airbender.Trace.Construction.ScheduledWrites

module
public import Proven.Trace.Construction.RegisterView

@[expose] public section
namespace Airbender.Trace.Construction.RegisterTokens
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def view (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32) : RegisterView.View where
  time := time
  regs := regs
  previous := RegisterSchedule.previous image time regs
  reads i := (image (.register (regs i))).2
  output := value

theorem token_encoding {p : Nat} (image : TimedMemory.Image) (cell : Cell) :
    token (TimedMemory.nativeImage (p := p) image) cell =
      ⟨cell.addressCode, Clock.encode (image cell).1, Registers.code (image cell).2⟩ := rfl

theorem edge_encoding {p : Nat} (write : TimedMemory.Write) (image : TimedMemory.Image) :
    (write.native (p := p)).edge (TimedMemory.nativeImage image) =
      (⟨write.cell.addressCode, Clock.encode (image write.cell).1, Registers.code (image write.cell).2⟩,
       ⟨write.cell.addressCode, Clock.encode write.time, Registers.code write.value⟩) := by
  simp [Construction.Write.edge, Construction.token, Construction.Write.apply, TimedMemory.Write.native,
    TimedMemory.nativeImage, Registers.code]

/-- The canonical port view matches the sequential native updates, including all
    predecessor clocks and values after earlier aliased refreshes. -/
theorem edges_view {p : Nat} (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32) :
    Construction.edges (TimedMemory.nativeImage (p := p) image)
        ((RegisterSchedule.writes image time regs value).map TimedMemory.Write.native) =
      (view image time regs value).tokens := by
  let stagedReads : Fin 3 → BitVec 32 :=
    ![(image (.register (regs 0))).2,
      (RegisterSchedule.afterFirst image time regs (.register (regs 1))).2,
      (RegisterSchedule.afterSecond image time regs (.register (regs 2))).2]
  have staged : Construction.edges (TimedMemory.nativeImage (p := p) image)
        ((RegisterSchedule.writes image time regs value).map TimedMemory.Write.native) =
      ({time := time, regs := regs, previous := RegisterSchedule.previous image time regs,
        reads := stagedReads, output := value} : RegisterView.View).tokens := by
    simp only [RegisterSchedule.writes, List.map_cons, List.map_nil, Construction.edges,
      edge_encoding, ← TimedMemory.native_update]
    rfl
  have same : stagedReads = (fun i => (image (.register (regs i))).2) := by
    funext i
    fin_cases i
    · rfl
    · exact RegisterSchedule.second_read image time regs
    · exact RegisterSchedule.last_read image time regs
  rw [same] at staged
  exact staged

theorem imported_edges {p : Nat} [CircuitField p] (w : Nat → ZMod p) (image : TimedMemory.Image)
    (time : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32) (aligned : time % 4 = 0)
    (same : ∀ i ∈ RegisterView.columns, w i = (view image time regs value).bank i) :
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken w port, writeToken UnifiedReduced.importedConstraintsTraceColumns w port)) =
      Construction.edges (TimedMemory.nativeImage image)
        ((RegisterSchedule.writes image time regs value).map TimedMemory.Write.native) :=
  (RegisterView.imported_tokens w (view image time regs value) aligned same).trans (edges_view image time regs value).symm

end Airbender.Trace.Construction.RegisterTokens

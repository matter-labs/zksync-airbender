module
public import Proven.Trace.Construction.CellView
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.Trace.Construction.CellTokens
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def view (image : TimedMemory.Image) (time : Nat) (first : RV.Reg) (second third : Cell)
    (value : BitVec 32) : CellView.View :=
  let ports : Fin 3 → Cell := ![.register first, second, third]
  { time := time, first := first, second := second, third := third,
    previous := CellSchedule.previous image time ports, reads := fun i => (image (ports i)).2, output := value }

theorem edges_view {p : Nat} (image : TimedMemory.Image) (time : Nat) (first : RV.Reg) (second third : Cell)
    (value : BitVec 32) :
    Construction.edges (TimedMemory.nativeImage (p := p) image)
      ((CellSchedule.writes image time ![.register first,second,third] value).map TimedMemory.Write.native) =
        (view image time first second third value).tokens := by
  let ports : Fin 3 → Cell := ![.register first,second,third]
  let stagedReads : Fin 3 → BitVec 32 :=
    ![(image (ports 0)).2,
      (CellSchedule.afterFirst image time ports (ports 1)).2,
      (CellSchedule.afterSecond image time ports (ports 2)).2]
  have staged : Construction.edges (TimedMemory.nativeImage (p := p) image)
      ((CellSchedule.writes image time ports value).map TimedMemory.Write.native) =
      ({time := time, first := first, second := second, third := third,
        previous := CellSchedule.previous image time ports, reads := stagedReads, output := value} : CellView.View).tokens := by
    simp only [CellSchedule.writes, List.map_cons, List.map_nil, Construction.edges,
      RegisterTokens.edge_encoding, ← TimedMemory.native_update]
    rfl
  have same : stagedReads = (fun i => (image (ports i)).2) := by
    funext i
    fin_cases i
    · rfl
    · exact CellSchedule.second_read image time ports
    · exact CellSchedule.last_read image time ports
  rw [same] at staged
  exact staged

theorem imported_edges {p : Nat} [CircuitField p] (w : Nat → ZMod p) (image : TimedMemory.Image)
    (time : Nat) (first : RV.Reg) (second third : Cell) (value : BitVec 32) (aligned : time % 4 = 0)
    (same : ∀ i ∈ CellView.columns, w i = (view image time first second third value).bank i) :
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken w port, writeToken UnifiedReduced.importedConstraintsTraceColumns w port)) =
      Construction.edges (TimedMemory.nativeImage image)
        ((CellSchedule.writes image time ![.register first,second,third] value).map TimedMemory.Write.native) :=
  (CellView.imported_tokens w (view image time first second third value) aligned same).trans
    (edges_view image time first second third value).symm

end Airbender.Trace.Construction.CellTokens

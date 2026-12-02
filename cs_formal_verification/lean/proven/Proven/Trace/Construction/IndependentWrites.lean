module
public import Proven.Trace.Construction.ScheduledWrites

@[expose] public section
namespace Airbender.Trace.Construction.IndependentWrites
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Distinct footprint cells let every native port read the same initial image,
    while the executed updates still construct the complete token permutation. -/
theorem edges_snapshot {p : Nat} (image : Image p) (writes : List (Write p))
    (distinct : (writes.map Write.cell).Nodup) :
    Construction.edges image writes = writes.map (fun write => write.edge image) := by
  induction writes generalizing image with
  | nil => rfl
  | cons write rest ih =>
    have unique := List.nodup_cons.mp distinct
    simp only [Construction.edges,List.map_cons,ih (write.apply image) unique.2]
    apply congrArg (List.cons (write.edge image))
    apply List.map_congr_left
    intro other member
    have different : other.cell ≠ write.cell := by
      intro same
      exact unique.1 (List.mem_map.mpr ⟨other,member,same⟩)
    simp [Write.edge,token,Write.apply,different]

theorem timed_edges_snapshot {p : Nat} (image : TimedMemory.Image) (writes : List TimedMemory.Write)
    (distinct : (writes.map TimedMemory.Write.cell).Nodup) :
    Construction.edges (TimedMemory.nativeImage (p := p) image) (writes.map TimedMemory.Write.native) =
      writes.map (fun write =>
        (⟨write.cell.addressCode,Clock.encode (image write.cell).1,Registers.code (image write.cell).2⟩,
         ⟨write.cell.addressCode,Clock.encode write.time,Registers.code write.value⟩)) := by
  have unique : ((writes.map (TimedMemory.Write.native (p := p))).map Write.cell).Nodup := by
    simpa only [List.map_map,Function.comp_def,TimedMemory.Write.native] using distinct
  rw [edges_snapshot _ _ unique,List.map_map]
  apply List.map_congr_left
  intro write member
  exact RegisterTokens.edge_encoding write image

theorem finish_unchanged (image : TimedMemory.Image) (writes : List TimedMemory.Write) (cell : Cell)
    (different : ∀ write ∈ writes, cell ≠ write.cell) : TimedMemory.finish image writes cell = image cell := by
  induction writes generalizing image with
  | nil => rfl
  | cons write rest ih =>
    change TimedMemory.finish (write.apply image) rest cell = image cell
    rw [ih (write.apply image) (fun other member => different other (List.mem_cons_of_mem _ member))]
    simp only [TimedMemory.Write.apply,ite_eq_right (different write List.mem_cons_self)]

/-- The final image at each independent worker port retains exactly its write. -/
theorem final_contents (image : TimedMemory.Image) (writes : List TimedMemory.Write)
    (distinct : (writes.map TimedMemory.Write.cell).Nodup) (write : TimedMemory.Write) (member : write ∈ writes) :
    TimedMemory.finish image writes write.cell = (write.time,write.value) := by
  induction writes generalizing image with
  | nil => cases member
  | cons head rest ih =>
    have unique := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with same | member
    · subst write
      change TimedMemory.finish (head.apply image) rest head.cell = _
      rw [finish_unchanged]
      · simp [TimedMemory.Write.apply]
      · intro other present same
        exact unique.1 (List.mem_map.mpr ⟨other,present,same.symm⟩)
    · exact ih (head.apply image) unique.2 member

end Airbender.Trace.Construction.IndependentWrites

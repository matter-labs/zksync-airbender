module
public import Proven.Trace.Construction.CellRow
public import Proven.Trace.Construction.TokenAssembly

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Native row ports are exactly the updates executed by its cell scheduler. -/
theorem Certificate.memory_steps {cells before image time} (cert : Certificate cells before image time)
    (aligned : time % 4 = 0) :
    cert.row.memorySteps = edges (TimedMemory.nativeImage image)
      ((CellSchedule.writes image time ![.register cert.first,cert.second,cert.third] cert.value).map TimedMemory.Write.native) :=
  CellTokens.imported_edges cert.assignment image time cert.first cert.second cert.third cert.value aligned cert.columns

/-- Construct the native memory permutation for one instruction. -/
theorem Certificate.memory {cells before image time} (cert : Certificate cells before image time)
    (distinct : cells.Nodup) (aligned : time % 4 = 0) :
    (cells.map (token (TimedMemory.nativeImage image)) ++ cert.row.writes).Perm
      (cells.map (token (TimedMemory.nativeImage cert.nextImage)) ++ cert.row.reads) := by
  have inside : ∀ write ∈ CellSchedule.writes image time ![.register cert.first,cert.second,cert.third] cert.value,
      write.cell ∈ cells := by
    intro write member
    simp only [CellSchedule.writes, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact cert.inside 0
    · exact cert.inside 1
    · exact cert.inside 2
  have matched := TimedMemory.native_permutation (p := proth120Modulus) cells
    distinct image (CellSchedule.writes image time ![.register cert.first,cert.second,cert.third] cert.value) inside
  rw [← cert.memory_steps aligned, memory_steps_writes, memory_steps_reads] at matched
  exact matched

end Airbender.Trace.Construction.CellRow

module
public import Proven.Trace.Construction.FieldRow
public import Proven.Trace.Construction.TokenAssembly

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct the native memory permutation for one instruction. -/
theorem Certificate.memory {profile cells before after image time} (cert : Certificate profile cells before after image time)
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
  have matched := TimedMemory.native_permutation (p := profile.modulus) cells
    distinct image cert.writes inside
  rw [← cert.memory_steps aligned, memory_steps_writes, memory_steps_reads] at matched
  exact matched

end Airbender.Trace.Construction.FieldRow

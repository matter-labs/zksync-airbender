module
public import Proven.Trace.Construction.RegisterRow
public import Proven.Trace.Construction.TokenAssembly

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Native row ports are exactly the updates executed by its register scheduler. -/
theorem Certificate.memory_steps {before image time} (cert : Certificate before image time)
    (aligned : time % 4 = 0) :
    cert.row.memorySteps = edges (TimedMemory.nativeImage image)
      ((RegisterSchedule.writes image time cert.regs cert.value).map TimedMemory.Write.native) :=
  RegisterTokens.imported_edges cert.assignment image time cert.regs cert.value aligned cert.columns

/-- Construct the native memory permutation for one instruction. -/
theorem Certificate.memory {before image time} (cert : Certificate before image time)
    (aligned : time % 4 = 0) :
    (Witness.registerCells.map (token (TimedMemory.nativeImage image)) ++ cert.row.writes).Perm
      (Witness.registerCells.map (token (TimedMemory.nativeImage cert.nextImage)) ++ cert.row.reads) := by
  have inside : ∀ write ∈ RegisterSchedule.writes image time cert.regs cert.value,
      write.cell ∈ Witness.registerCells := by
    intro write member
    simp only [RegisterSchedule.writes, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact Witness.register_mem _
  have matched := TimedMemory.native_permutation (p := proth120Modulus) Witness.registerCells
    Witness.registerCells_nodup image (RegisterSchedule.writes image time cert.regs cert.value) inside
  rw [← cert.memory_steps aligned, memory_steps_writes, memory_steps_reads] at matched
  exact matched

end Airbender.Trace.Construction.RegisterRow

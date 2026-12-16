module
public import Proven.Trace.Construction.Memory
public import Proven.Trace.Construction.State
public import Human.Compiler.NativeMemory

@[expose] public section
namespace Airbender.Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
variable {Kind : Type} [CircuitLayout Kind]

theorem memory_steps_reads (row : Row p Kind) : row.memorySteps.map Prod.fst = row.reads := by
  simp only [Row.memorySteps, Row.reads, List.map_map, Function.comp_def]

theorem memory_steps_writes (row : Row p Kind) : row.memorySteps.map Prod.snd = row.writes := by
  simp only [Row.memorySteps, Row.writes, List.map_map, Function.comp_def]

theorem flat_memory_reads (rows : List (Row p Kind)) :
    (rows.flatMap Row.memorySteps).map Prod.fst = rows.flatMap Row.reads := by
  simp only [List.map_flatMap, memory_steps_reads]

theorem flat_memory_writes (rows : List (Row p Kind)) :
    (rows.flatMap Row.memorySteps).map Prod.snd = rows.flatMap Row.writes := by
  simp only [List.map_flatMap, memory_steps_writes]

/-- Assemble the complete native PC/RAM matching from the constructed boundary path
    and cell updates. Local port equalities bind the imported row to those updates;
    no state or memory permutation is an input. -/
theorem native_tokens (rows : List (Row p Kind)) (start : PCState.State p)
    (states : List (PCState.State p)) (cells : List Cell) (distinct : cells.Nodup)
    (image : Image p) (writes : List (Write p))
    (inside : ∀ write ∈ writes, write.cell ∈ cells)
    (linked : rows.map (fun row => (row.start, row.finish)) = links start states)
    (ports : rows.flatMap Row.memorySteps = edges image writes) :
    (((start :: rows.map Row.finish).map Compiler.NativeMemory.stateToken) ++
      cells.map (token image) ++ rows.flatMap Row.writes).Perm
    (((endpoint start states :: rows.map Row.start).map Compiler.NativeMemory.stateToken) ++
      cells.map (token (finish image writes)) ++ rows.flatMap Row.reads) := by
  have ends : rows.map Row.finish = (links start states).map Prod.snd := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) linked
  have starts : rows.map Row.start = (links start states).map Prod.fst := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) linked
  have outputs : rows.flatMap Row.writes = (edges image writes).map Prod.snd := by
    simpa only [flat_memory_writes] using congrArg (List.map Prod.snd) ports
  have inputsEq : rows.flatMap Row.reads = (edges image writes).map Prod.fst := by
    simpa only [flat_memory_reads] using congrArg (List.map Prod.fst) ports
  have statePermutation := (state_permutation start states).map Compiler.NativeMemory.stateToken
  rw [← ends, ← starts] at statePermutation
  have memoryPermutation := memory_permutation cells distinct writes inside image
  rw [← outputs, ← inputsEq] at memoryPermutation
  simpa only [List.append_assoc] using statePermutation.append memoryPermutation

end Airbender.Trace.Construction

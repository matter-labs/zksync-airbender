module
public import Proven.Compiler.LegacyCompleteness.Lookups.Tuples
public import Proven.KernelExact

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member48 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand48.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand48.input.fields physical) (List.mem_append_right (b := operand48.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand48.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 3) (by change 3 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member49 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand49.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand49.input.fields physical) (List.mem_append_right (b := operand49.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand49.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 4) (by change 4 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member50 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand50.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand50.input.fields physical) (List.mem_append_right (b := operand50.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand50.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 5) (by change 5 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member51 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand51.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand51.input.fields physical) (List.mem_append_right (b := operand51.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand51.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 6) (by change 6 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member52 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand52.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand52.input.fields physical) (List.mem_append_right (b := operand52.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand52.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 7) (by change 7 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member53 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand53.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand53.input.fields physical) (List.mem_append_right (b := operand53.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand53.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 8) (by change 8 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member54 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand54.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand54.input.fields physical) (List.mem_append_right (b := operand54.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand54.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 9) (by change 9 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member55 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand55.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand55.input.fields physical) (List.mem_append_right (b := operand55.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand55.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 10) (by change 10 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member56 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand56.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand56.input.fields physical) (List.mem_append_right (b := operand56.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand56.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 11) (by change 11 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member57 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand57.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand57.input.fields physical) (List.mem_append_right (b := operand57.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand57.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 12) (by change 12 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member58 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand58.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand58.input.fields physical) (List.mem_append_right (b := operand58.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand58.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 13) (by change 13 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member59 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand59.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand59.input.fields physical) (List.mem_append_right (b := operand59.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand59.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 14) (by change 14 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member60 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand60.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand60.input.fields physical) (List.mem_append_right (b := operand60.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_left (a := operand60.input.fields physical) (as := tuple0_001 physical) ((tuple0_002 physical ++ [])) (List.getElem_mem (l := tuple0_001 physical) (n := 15) (by change 15 < 16; decide))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member61 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand61.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand61.input.fields physical) (List.mem_append_right (b := operand61.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand61.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand61.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 0) (by change 0 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member62 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand62.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand62.input.fields physical) (List.mem_append_right (b := operand62.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand62.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand62.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 1) (by change 1 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member63 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand63.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand63.input.fields physical) (List.mem_append_right (b := operand63.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand63.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand63.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 2) (by change 2 < 9; decide)))))


end Airbender.Compiler.LegacyCompleteness.Lookups

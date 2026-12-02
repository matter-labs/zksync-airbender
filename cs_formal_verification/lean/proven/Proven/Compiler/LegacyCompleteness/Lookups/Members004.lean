module
public import Proven.Compiler.LegacyCompleteness.Lookups.Tuples
public import Proven.KernelExact

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member64 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand64.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand64.input.fields physical) (List.mem_append_right (b := operand64.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand64.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand64.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 3) (by change 3 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member65 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand65.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand65.input.fields physical) (List.mem_append_right (b := operand65.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand65.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand65.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 4) (by change 4 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member66 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand66.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand66.input.fields physical) (List.mem_append_right (b := operand66.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand66.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand66.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 5) (by change 5 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member67 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand67.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand67.input.fields physical) (List.mem_append_right (b := operand67.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand67.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand67.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 6) (by change 6 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member68 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand68.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand68.input.fields physical) (List.mem_append_right (b := operand68.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand68.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand68.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 7) (by change 7 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member69 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand69.input.fields physical = LegacyCompleteness.rows 0 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 0) (values := operand69.input.fields physical) (List.mem_append_right (b := operand69.input.fields physical) (bs := (tuple0_001 physical ++ (tuple0_002 physical ++ []))) (tuple0_000 physical) (List.mem_append_right (b := operand69.input.fields physical) (bs := (tuple0_002 physical ++ [])) (tuple0_001 physical) (List.mem_append_left (a := operand69.input.fields physical) (as := tuple0_002 physical) ([]) (List.getElem_mem (l := tuple0_002 physical) (n := 8) (by change 8 < 9; decide)))))

/-- Exact native matching supplies the public row for this primitive tuple. -/
theorem member70 (physical : GKRAddress → F)
    (arguments : NativeLookups.Arguments (Captures.Keccak.imported.circuit) (LegacyCompleteness.Lookups.selectors) physical (LegacyCompleteness.rows)) :
    ∃ index, operand70.input.fields physical = LegacyCompleteness.rows 2 index := by
  kernel_exact LegacyCompleteness.Setup.native_member  (physical := physical) (tuples := tuples physical) arguments (binding physical) (group := 2) (values := operand70.input.fields physical) (List.mem_append_right (b := operand70.input.fields physical) (bs := (tuple2_001 physical ++ [])) (tuple2_000 physical) (List.mem_append_left (a := operand70.input.fields physical) (as := tuple2_001 physical) ([]) (List.getElem_mem (l := tuple2_001 physical) (n := 13) (by change 13 < 14; decide))))


end Airbender.Compiler.LegacyCompleteness.Lookups

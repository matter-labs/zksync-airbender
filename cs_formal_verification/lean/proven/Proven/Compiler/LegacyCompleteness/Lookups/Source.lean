module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries000
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries001
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries002
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries003
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries004
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries005
public import Proven.Compiler.LegacyCompleteness.Setup

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- One complete segment of the imported description lookups. -/
noncomputable def queries000 : List (Lookup F) := [sourceLookup70, sourceLookup29, sourceLookup30, sourceLookup31, sourceLookup32, sourceLookup33, sourceLookup34, sourceLookup35, sourceLookup36, sourceLookup37, sourceLookup38, sourceLookup39, sourceLookup40, sourceLookup41, sourceLookup42, sourceLookup43]

/-- One complete segment of the imported description lookups. -/
noncomputable def queries001 : List (Lookup F) := [sourceLookup44, sourceLookup45, sourceLookup46, sourceLookup47, sourceLookup48, sourceLookup49, sourceLookup50, sourceLookup51, sourceLookup52, sourceLookup53, sourceLookup54, sourceLookup55, sourceLookup56, sourceLookup57, sourceLookup58, sourceLookup59]

/-- One complete segment of the imported description lookups. -/
noncomputable def queries002 : List (Lookup F) := [sourceLookup60, sourceLookup61, sourceLookup62, sourceLookup63, sourceLookup64, sourceLookup65, sourceLookup66, sourceLookup67, sourceLookup68, sourceLookup69, sourceLookup0, sourceLookup1, sourceLookup2, sourceLookup3, sourceLookup4, sourceLookup5]

/-- One complete segment of the imported description lookups. -/
noncomputable def queries003 : List (Lookup F) := [sourceLookup6, sourceLookup7, sourceLookup8, sourceLookup9, sourceLookup10, sourceLookup11, sourceLookup12, sourceLookup13, sourceLookup14, sourceLookup15, sourceLookup16, sourceLookup17, sourceLookup18, sourceLookup19, sourceLookup20, sourceLookup21]

/-- One complete segment of the imported description lookups. -/
noncomputable def queries004 : List (Lookup F) := [sourceLookup22, sourceLookup23, sourceLookup24, sourceLookup25, sourceLookup26, sourceLookup27, sourceLookup28, sourceLookup70]

/-- Every imported lookup, including repeated alignment queries, in source order. -/
noncomputable def sourceQueries : List (Lookup F) :=
  (queries000 ++ (queries001 ++ (queries002 ++ (queries003 ++ (queries004 ++ [])))))

/-- The checked query list is exactly the full imported worker lookup list. -/
theorem source_binding : FlatOperation.lookups (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows)) = sourceQueries := by kernel_rfl


end Airbender.Compiler.LegacyCompleteness.Lookups

module
public import Proven.Compiler.UnifiedLookupShape.Fields000
public import Proven.Compiler.UnifiedLookupShape.Fields001
public import Proven.Compiler.UnifiedLookupShape.Fields002

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic
set_option warningAsError true

theorem source_fields (setup : Table F (Airbender.fields 10)) (logical : Nat → F) (i : Fin 26) :
    sourceTuple logical i = (sourceLookup setup i).entry.toList.map (fun e => e.eval (Verification.environment logical)) := by
  simp only [Vector.toList, ← sourceEntry_eq]
  fin_cases i
  · exact source_fields0 setup logical
  · exact source_fields1 setup logical
  · exact source_fields2 setup logical
  · exact source_fields3 setup logical
  · exact source_fields4 setup logical
  · exact source_fields5 setup logical
  · exact source_fields6 setup logical
  · exact source_fields7 setup logical
  · exact source_fields8 setup logical
  · exact source_fields9 setup logical
  · exact source_fields10 setup logical
  · exact source_fields11 setup logical
  · exact source_fields12 setup logical
  · exact source_fields13 setup logical
  · exact source_fields14 setup logical
  · exact source_fields15 setup logical
  · exact source_fields16 setup logical
  · exact source_fields17 setup logical
  · exact source_fields18 setup logical
  · exact source_fields19 setup logical
  · exact source_fields20 setup logical
  · exact source_fields21 setup logical
  · exact source_fields22 setup logical
  · exact source_fields23 setup logical
  · exact source_fields24 setup logical
  · exact source_fields25 setup logical

end Airbender.Compiler.CPUWitnesses.Unified.Completeness

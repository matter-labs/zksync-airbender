module
public import Human.Compiler.Captures.Keccak
public import Human.Compiler.NativeLookups
public import Human.Circuits.Keccak.Tables.Controller

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
open NativeArithmetic

/-- The legacy capture's public table on its complete native trace domain. -/
noncomputable def rows : Fin 3 → Fin Captures.Keccak.imported.circuit.trace_len → List F := fun group index =>
  if group.val = 0 then
    if bound : index.val < 1249281 then
      (Keccak.setupRow Keccak.Controller.rows ⟨index.val,bound⟩).toList.map (fun n : Nat => (n : F))
    else List.replicate 8 0
  else if group.val = 1 then [if index.val < 65536 then (index.val : F) else 0]
  else [if index.val < Trace.timestampBase then (index.val : F) else 0]

end Airbender.Compiler.LegacyCompleteness

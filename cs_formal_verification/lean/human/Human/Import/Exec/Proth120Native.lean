-- Emitter results are checked against the raw JSON by `Proth120.NativeImportClaim`.
module
public import Human.Import.Proth120Native
public meta import Human.Import.Proth120Native
public import Human.Import.TranscribeCommand
public meta import Human.Import.TranscribeCommand

public meta section
namespace Airbender.Compiler.Proth120Native
open Lean Elab Command

deriving instance ToExpr for Query

/-- Read the exact physical placements and every sparse quadratic gate of the cached layers. -/
elab "import_proth120_native " gates:ident placements:ident queries:ident " from " path:str : command => do
  let src ← IO.FS.readFile path.getString
  let data : Except String (List Gate × List (Nat × GKRAddress) × List Query) := do
    let json ← Json.parse src.toUTF8
    projection json
  let (gs, ps, qs) ← match data with
    | .ok result => pure result
    | .error msg => throwError "cannot read native arithmetic: {msg}"
  let ns ← getCurrNamespace
  liftCoreM do
    addTranscribedDef (ns ++ gates.getId) (toTypeExpr (List Gate)) (toExpr gs)
    addTranscribedDef (ns ++ queries.getId) (toTypeExpr (List Query)) (toExpr qs)
    addTranscribedDef (ns ++ placements.getId) (toTypeExpr (List (Nat × GKRAddress))) (toExpr ps)

end Airbender.Compiler.Proth120Native

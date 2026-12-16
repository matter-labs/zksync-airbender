-- Emitter results are checked against the raw JSON by `Proth120.ArtifactImportClaim`.
module
public import Human.Import.Proth120
public meta import Human.Import.Proth120
public import Human.Import.TranscribeCommand
public meta import Human.Import.TranscribeCommand
public import Human.Import.InitsTeardownsLayout
public meta import Human.Import.InitsTeardownsLayout
public import Human.Import.Operations
public meta import Human.Import.Operations
public meta import Human.Import.Exec.FastColumns

public meta section
namespace Airbender.UnifiedReduced.Proth120
open Lean Elab Command

private instance {n : Nat} : ToExpr (Vector Nat n) where
  toExpr a := mkApp4 (mkConst ``Vector.mk [0]) (mkConst ``Nat) (mkNatLit n) (toExpr a.toArray)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n))
  toTypeExpr := mkApp2 (mkConst ``Vector [0]) (mkConst ``Nat) (mkNatLit n)

deriving instance ToExpr for RowSource
deriving instance ToExpr for LayoutMetadata
deriving instance ToExpr for Airbender.Trace.TimestampPort
deriving instance ToExpr for Airbender.Trace.TraceColumns
deriving instance ToExpr for Airbender.Trace.DecoderColumns
deriving instance ToExpr for Airbender.Verification.IndirectPort
deriving instance ToExpr for Airbender.Trace.MemoryAddress
deriving instance ToExpr for Airbender.Trace.WordColumns
deriving instance ToExpr for Airbender.Trace.MemoryPort

private abbrev J := Airbender.Json.Value
private abbrev E := Airbender.Expression Int

private def term : E → CommandElabM (TSyntax `term)
  | .const n => do
    let lit ← if n ≥ 0 then `(Int.ofNat $(quote n.toNat)) else `(Int.negSucc $(quote (-n - 1).toNat))
    `(Airbender.Expression.const (Int.cast $lit))
  | .var v => `(Airbender.Expression.var ⟨$(quote v.index)⟩)
  | .add a b => do `(Airbender.Expression.add $(← term a) $(← term b))
  | .mul a b => do `(Airbender.Expression.mul $(← term a) $(← term b))

private def readOrFail (x : Except String α) : CommandElabM α :=
  match x with | .ok a => pure a | .error msg => throwError "Proth120 layout: {msg}"

/-- Transcribe the retained equations, range queries, pooled lookup entries and inline window geometry. -/
elab "import_proth120_rows " name:ident layoutName:ident " from " path:str : command => do
  let bytes := (← IO.FS.readFile path.getString).toUTF8
  let json ← readOrFail <| Json.parse bytes
  let metadata ← readOrFail <| layoutMetadata json
  let c := metadata.geometry
  let pl := c.placements
  let source ← readOrFail (RowSource.read json)
  let ss ← readOrFail (source.statements.mapM statement)
  let ranges ← readOrFail (RowSource.scalars source.ranges c)
  let queries ← readOrFail (source.tables c)
  let timestamps ← readOrFail (RowSource.scalars source.clocks c)
  let eqs ← ss.mapM fun e => do `(Airbender.FlatOperation.assert $(← term e))
  let small ← ranges.mapM fun e => do `(Airbender.FlatOperation.lookup (Airbender.Verification.range16 $(← term e)))
  let setup := mkIdent `setup
  let tables ← queries.mapM fun q => do
    let entries ← q.toArray.mapM term
    `(Airbender.FlatOperation.lookup { table := ($setup).toRaw, entry := #v[$[$entries],*] })
  let ops := (eqs ++ small ++ tables).toArray
  let prime := mkIdent `p
  elabCommand (← `(def $name {$prime : Nat} [Fact (Nat.Prime $prime)] ($setup : Airbender.Table (ZMod $prime) (Airbender.fields 10)) :
    List (Airbender.FlatOperation (ZMod $prime)) := [$[$ops],*]))
  let clockOps := (← timestamps.mapM fun e => do
    `(Airbender.FlatOperation.lookup (Airbender.Trace.timestampLookup $(← term e)))).toArray
  let clockName := mkIdent (name.getId.appendAfter "TimestampLookups")
  elabCommand (← `(def $clockName {$prime : Nat} [Fact (Nat.Prime $prime)] : List (Airbender.FlatOperation (ZMod $prime)) :=
    [$[$clockOps],*]))
  let base := (← getCurrNamespace) ++ name.getId
  let columns ← readOrFail (Fast.traceColumns pl c)
  let ports ← readOrFail (Fast.memoryPorts pl c)
  let decoder ← readOrFail (Fast.decoderColumns pl c)
  liftCoreM do
    addTranscribedDef (base.appendAfter "Source") (toTypeExpr RowSource) (toExpr source)
    addTranscribedDef (base.appendAfter "LayoutSource") (toTypeExpr LayoutMetadata) (toExpr metadata)
    addTranscribedDef (base.appendAfter "TraceColumns") (toTypeExpr Trace.TraceColumns) (toExpr columns)
    addTranscribedDef (base.appendAfter "MemoryPorts") (toTypeExpr (Array Trace.MemoryPort)) (toExpr ports)
    addTranscribedDef (base.appendAfter "DecoderColumns") (toTypeExpr Trace.DecoderColumns) (toExpr decoder)
  let layout ← readOrFail (c.initsTeardownsLayout false)
  let pair (v : Vector Nat 2) := `(#v[$(quote v[0]), $(quote v[1])])
  let sets := (← layout.sets.mapM fun s => do
    `(Airbender.InitsTeardowns.TeardownSet.mk $(← pair s.value) $(← pair s.timestamp)))
  elabCommand (← `(def $layoutName : Airbender.InitsTeardowns.Layout :=
    ⟨$(quote layout.traceLog), $(quote layout.wordBits), #[$[$sets],*]⟩))

end Airbender.UnifiedReduced.Proth120

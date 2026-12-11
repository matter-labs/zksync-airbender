module
public import Human.Helpers.Core.CircuitField
public import Human.Import.Exec.Decode
public import Human.Import.Operations
public import Human.Import.InitsTeardownsLayout

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120

abbrev montgomeryInverse := CircuitField.montgomeryInverse proth120Modulus
abbrev signedScalar (raw : BoundedNat proth120Modulus) := CircuitField.signedScalar proth120Modulus raw.val

def jsonMember (v : Json.Value) (key : String) : Except String Json.Value := do
  let .obj fields := v | throw s!"expected object containing {key}"
  let some value := fields.lookup key | throw s!"missing {key}"
  return value

def jsonArray : Json.Value → Except String (List Json.Value)
  | .arr xs => .ok xs
  | _ => .error "expected an array"

def fieldAs [Decode α] (obj : Json.Value) (key : String) : Except String α := do
  Decode.decode (← jsonMember obj key)

mutual
/-- Structured `Sum` and `Product` retain the fold order used by `Import.expression`. -/
def expr : Json.Value → Except String (Expression Int)
  | .obj [(tag, x)] => do
    match tag with
    | "Var" => return .var ⟨← Decode.decode x⟩
    | "Constant" => return .const (signedScalar (← Decode.decode x))
    | "Sum" => return (← exprItems x).foldl .add (.const 0)
    | "Product" => return (← exprItems x).foldl .mul (.const 1)
    | _ => throw "unknown structured expression"
  | _ => .error "invalid structured expression"
def exprItems : Json.Value → Except String (List (Expression Int))
  | .arr xs => exprList xs
  | _ => .error "expected expression array"
def exprList : List Json.Value → Except String (List (Expression Int))
  | [] => .ok []
  | x :: xs => do return (← expr x) :: (← exprList xs)
end

def statement (v : Json.Value) : Except String (Expression Int) := do
  let .obj [(tag, data)] := v | throw "invalid structured statement"
  let e ← jsonMember data "expr"
  let rhs ← expr e
  match tag with
  | "AssertZero" => return rhs
  | "Define" => return .add (.var ⟨← fieldAs data "dst"⟩) (.mul (.const (-1)) rhs)
  | _ => throw s!"unsupported statement {tag}"

/-- Resolve native affine queries through the same checked placement and scratch aliases as BabyBear. -/
def affine (c : Circuit) (v : Json.Value) : Except String (Expression Int) := do
  let terms : List (BoundedNat proth120Modulus × GKRAddress) ← fieldAs v "linear_terms"
  let constant := signedScalar (← fieldAs v "constant")
  let mut e : Expression Int := .add (.const 0) (.const constant)
  for (raw, address) in terms do
    let var := ← c.logicalVariable address
    e := .add e (.mul (.mul (.const 1) (.const (signedScalar raw))) (.var ⟨var⟩))
  return e

/-- The four source sections supplying the unified logical row, retained before any coefficient
    decoding, expression translation, or physical-to-logical column resolution. -/
structure RowSource where
  statements : List Json.Value
  ranges : List Json.Value
  pooled : List Json.Value
  clocks : List Json.Value

def RowSource.read (json : Json.Value) : Except String RowSource := do
  let sectionOf (key : String) := do jsonArray (← jsonMember json key)
  return ⟨← sectionOf "structured_statements", ← sectionOf "range_check_16_lookup_expressions",
    ← sectionOf "generic_lookups", ← sectionOf "timestamp_range_check_lookup_expressions"⟩

def RowSource.scalars (xs : List Json.Value) (c : Circuit) : Except String (List (Expression Int)) :=
  xs.mapIdxM fun i q => do
    unless (← fieldAs q "lookup_set_index") == i do throw "range lookup index mismatch"
    affine c (← jsonMember q "input")

def RowSource.tables (src : RowSource) (c : Circuit) : Except String (List (Vector (Expression Int) 10)) := do
  unless c.tables_ids_in_generic_lookups && c.generic_lookup_tables_width == 10 && c.has_decoder_lookup &&
      c.num_generic_lookups == 6 && src.pooled.length == 5 do throw "unexpected unified lookup profile"
  src.pooled.mapIdxM fun i q => do
    let xs := (← (← jsonArray (← jsonMember q "columns")).mapM (affine c)).toArray
    unless (← fieldAs q "lookup_set_index") == i do throw "invalid pooled lookup index"
    if h : xs.size = 10 then return ⟨xs, h⟩ else throw "invalid pooled lookup width"

def castExpr {p : Nat} : Expression Int → Expression (ZMod p)
  | .var v => .var ⟨v.index⟩
  | .const n => .const (Int.cast n)
  | .add a b => .add (castExpr a) (castExpr b)
  | .mul a b => .mul (castExpr a) (castExpr b)

/-- The asserted polynomials and the fifteen range, five pooled and eight clock queries,
    interpreted directly from the respective serialized row sections. -/
def RowSource.operations {p : Nat} [Fact p.Prime] (r : RowSource) (c : Circuit)
    (setup : Table (ZMod p) (fields 10)) :
    Except String (List (FlatOperation (ZMod p)) × List (FlatOperation (ZMod p))) := do
  let eqs ← r.statements.mapM statement
  let small ← scalars r.ranges c
  let fixed ← r.tables c
  let clocks ← scalars r.clocks c
  return (eqs.map (fun e => .assert (castExpr e)) ++
    small.map (fun e => .lookup (Verification.range16 (castExpr e))) ++
    fixed.map (fun v => .lookup ⟨setup.toRaw, v.map castExpr⟩),
    clocks.map (fun e => .lookup (Trace.timestampLookup (castExpr e))))

/-- The decoded geometry and selected RAM graph. Coefficient-bearing constraint sections
    are checked separately by `RowSource`; this projection is not a full `Circuit`. -/
structure LayoutMetadata where
  trace_len : Nat
  table_offsets : Array U32
  total_tables_size : Nat
  offset_for_decoder_table : Nat
  has_decoder_lookup : Bool
  memoryLayers : Array GKRLayerDescription
  global_output_map : ObjectMap OutputType (Array GKRAddress)
  memory_layout : GKRMemoryLayout
  witness_layout : GKRWitnessLayout
  scratch_space_size : Nat
  num_generic_lookups : Nat
  placement_data : ObjectMap Nat GKRAddress
  generic_lookup_tables_width : Nat
  decode_table_columns_mask : Array Bool
  tables_ids_in_generic_lookups : Bool
  variable_names : ObjectMap Nat String
  scratch_space_mapping : Array (GKRAddress × Nat)
  scratch_space_mapping_rev : ObjectMap Nat GKRAddress
  aux_layout_data : GKRAuxLayoutData
  timestampQueryCount : Nat

/-- Adapter for geometry-only import functions. Empty constraint sections and zero clock
    expressions are intentionally not part of the certified metadata; row semantics use `RowSource`. -/
def LayoutMetadata.geometry (m : LayoutMetadata) : Circuit :=
  { trace_len := m.trace_len, table_offsets := m.table_offsets, total_tables_size := m.total_tables_size,
    offset_for_decoder_table := m.offset_for_decoder_table, has_decoder_lookup := m.has_decoder_lookup,
    layers := m.memoryLayers, global_output_map := m.global_output_map, memory_layout := m.memory_layout,
    witness_layout := m.witness_layout, scratch_space_size := m.scratch_space_size,
    num_generic_lookups := m.num_generic_lookups, placement_data := m.placement_data,
    generic_lookup_tables_width := m.generic_lookup_tables_width, decode_table_columns_mask := m.decode_table_columns_mask,
    tables_ids_in_generic_lookups := m.tables_ids_in_generic_lookups, variable_names := m.variable_names,
    scratch_space_mapping := m.scratch_space_mapping, scratch_space_mapping_rev := m.scratch_space_mapping_rev,
    aux_layout_data := m.aux_layout_data,
    timestamp_range_check_lookup_expressions := (Array.range m.timestampQueryCount).map fun i =>
      ⟨⟨#[], ⟨⟨0, by decide⟩⟩⟩, i⟩,
    degree_1_constraints := #[], degree_2_constraints := #[], structured_statements := #[],
    range_check_16_lookup_expressions := #[], generic_lookups := #[], _marker := .null }

/-- Read the geometry fields and explicitly select the native RAM cache and product graph. -/
def layoutMetadata (obj : Json.Value) : Except String LayoutMetadata := do
  let layers ← (← jsonArray (← jsonMember obj "layers")).mapM fun layer => do
    let gates (key : String) := do
      let mut selected := #[]
      for g in ← jsonArray (← jsonMember layer key) do
        let .obj [(tag, _)] ← jsonMember g "enforced_relation" | throw "malformed native gate"
        if ["InitsOrTeardownsInitialPair", "InitialGrandProductFromCaches", "TrivialProduct",
            "MaskIntoIdentityProduct", "CopyInBaseField", "CopyInExtensionField"].contains tag then
          selected := selected.push (← Decode.decode g)
      return selected
    let caches ← (← jsonArray (← jsonMember layer "cached_relations")).filterMapM fun v => do
      let .arr [_, .obj [(tag, _)]] := v | throw "invalid cached relation"
      if tag == "MemoryTuple" then some <$> Decode.decode v else pure none
    return (⟨← fieldAs layer "layer", ← gates "gates_with_external_connections", caches.toArray, ← gates "gates",
      ← fieldAs layer "intermediate_layer_width"⟩ : GKRLayerDescription)
  return {
    trace_len := ← fieldAs obj "trace_len",
    table_offsets := ← fieldAs obj "table_offsets",
    total_tables_size := ← fieldAs obj "total_tables_size",
    offset_for_decoder_table := ← fieldAs obj "offset_for_decoder_table",
    has_decoder_lookup := ← fieldAs obj "has_decoder_lookup",
    global_output_map := ← fieldAs obj "global_output_map",
    memory_layout := ← fieldAs obj "memory_layout",
    witness_layout := ← fieldAs obj "witness_layout",
    scratch_space_size := ← fieldAs obj "scratch_space_size",
    num_generic_lookups := ← fieldAs obj "num_generic_lookups",
    placement_data := ← fieldAs obj "placement_data",
    generic_lookup_tables_width := ← fieldAs obj "generic_lookup_tables_width",
    decode_table_columns_mask := ← fieldAs obj "decode_table_columns_mask",
    tables_ids_in_generic_lookups := ← fieldAs obj "tables_ids_in_generic_lookups",
    variable_names := ← fieldAs obj "variable_names",
    scratch_space_mapping := ← fieldAs obj "scratch_space_mapping",
    scratch_space_mapping_rev := ← fieldAs obj "scratch_space_mapping_rev",
    aux_layout_data := ← fieldAs obj "aux_layout_data",
    memoryLayers := layers.toArray,
    timestampQueryCount := (← jsonArray (← jsonMember obj "timestamp_range_check_lookup_expressions")).length }

end Airbender.UnifiedReduced.Proth120

module
public import Proven.Compiler.LegacyCompleteness.Setup
public import Proven.KernelRfl

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- One actual resolved primitive operand. -/
noncomputable def operand48 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 89))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 97))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 105))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 19⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions48 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 152])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 160])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 168])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup48 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions48⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields48 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 152])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 160])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 168])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values48 (logical : Nat → F) :
    (sourceExpressions48.map (Verification.environment logical)).toList = sourceFields48 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics48 (logical : Nat → F) :
    (sourceLookup48).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields48 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions48 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values48 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values48 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand49 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 90))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 98))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 106))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 20⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions49 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 153])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 161])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 169])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup49 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions49⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields49 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 153])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 161])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 169])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values49 (logical : Nat → F) :
    (sourceExpressions49.map (Verification.environment logical)).toList = sourceFields49 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics49 (logical : Nat → F) :
    (sourceLookup49).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields49 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions49 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values49 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values49 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand50 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 91))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 99))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 107))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 21⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions50 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 154])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 162])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 170])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup50 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions50⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields50 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 154])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 162])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 170])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values50 (logical : Nat → F) :
    (sourceExpressions50.map (Verification.environment logical)).toList = sourceFields50 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics50 (logical : Nat → F) :
    (sourceLookup50).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields50 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions50 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values50 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values50 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand51 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 92))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 100))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 108))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 22⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions51 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 155])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 163])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 171])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup51 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions51⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields51 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 155])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 163])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 171])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values51 (logical : Nat → F) :
    (sourceExpressions51.map (Verification.environment logical)).toList = sourceFields51 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics51 (logical : Nat → F) :
    (sourceLookup51).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields51 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions51 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values51 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values51 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand52 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 93))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 101))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 109))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 23⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions52 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 156])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 164])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 172])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup52 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions52⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields52 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 156])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 164])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 172])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values52 (logical : Nat → F) :
    (sourceExpressions52.map (Verification.environment logical)).toList = sourceFields52 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics52 (logical : Nat → F) :
    (sourceLookup52).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields52 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions52 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values52 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values52 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand53 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 94))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 102))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 110))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 24⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions53 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 157])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 165])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 173])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup53 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions53⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields53 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 157])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 165])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 173])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values53 (logical : Nat → F) :
    (sourceExpressions53.map (Verification.environment logical)).toList = sourceFields53 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics53 (logical : Nat → F) :
    (sourceLookup53).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields53 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions53 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values53 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values53 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand54 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 111))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 119))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 127))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 25⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions54 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 174])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 182])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 190])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup54 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions54⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields54 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 174])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 182])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 190])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values54 (logical : Nat → F) :
    (sourceExpressions54.map (Verification.environment logical)).toList = sourceFields54 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics54 (logical : Nat → F) :
    (sourceLookup54).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields54 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions54 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values54 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values54 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand55 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 112))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 120))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 128))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 26⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions55 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 175])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 183])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 191])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup55 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions55⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields55 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 175])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 183])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 191])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values55 (logical : Nat → F) :
    (sourceExpressions55.map (Verification.environment logical)).toList = sourceFields55 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics55 (logical : Nat → F) :
    (sourceLookup55).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields55 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions55 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values55 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values55 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand56 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 113))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 121))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 129))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 27⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions56 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 176])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 184])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 192])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup56 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions56⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields56 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 176])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 184])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 192])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values56 (logical : Nat → F) :
    (sourceExpressions56.map (Verification.environment logical)).toList = sourceFields56 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics56 (logical : Nat → F) :
    (sourceLookup56).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields56 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions56 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values56 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values56 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand57 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 114))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 122))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 130))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 28⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions57 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 177])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 185])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 193])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup57 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions57⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields57 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 177])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 185])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 193])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values57 (logical : Nat → F) :
    (sourceExpressions57.map (Verification.environment logical)).toList = sourceFields57 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics57 (logical : Nat → F) :
    (sourceLookup57).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields57 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions57 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values57 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values57 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand58 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 115))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 123))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 131))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 29⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions58 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 178])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 186])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 194])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup58 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions58⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields58 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 178])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 186])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 194])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values58 (logical : Nat → F) :
    (sourceExpressions58.map (Verification.environment logical)).toList = sourceFields58 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics58 (logical : Nat → F) :
    (sourceLookup58).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields58 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions58 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values58 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values58 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand59 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 116))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 124))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 132))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 30⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions59 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 179])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 187])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 195])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup59 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions59⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields59 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 179])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 187])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 195])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values59 (logical : Nat → F) :
    (sourceExpressions59.map (Verification.environment logical)).toList = sourceFields59 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics59 (logical : Nat → F) :
    (sourceLookup59).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields59 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions59 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values59 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values59 logical).trans same⟩


end Airbender.Compiler.LegacyCompleteness.Lookups

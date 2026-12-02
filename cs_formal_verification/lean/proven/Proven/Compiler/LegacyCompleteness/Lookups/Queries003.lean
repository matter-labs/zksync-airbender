module
public import Proven.Compiler.LegacyCompleteness.Setup
public import Proven.KernelRfl

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- One actual resolved primitive operand. -/
noncomputable def operand36 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 45))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 53))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 61))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨134217647, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 7⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions36 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 108])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 116])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 124])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨134217647, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup36 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions36⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields36 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 108])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 116])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 124])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨134217647, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values36 (logical : Nat → F) :
    (sourceExpressions36.map (Verification.environment logical)).toList = sourceFields36 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics36 (logical : Nat → F) :
    (sourceLookup36).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields36 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions36 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values36 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values36 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand37 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 46))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 54))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 62))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨134217647, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 8⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions37 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 109])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 117])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 125])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨134217647, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup37 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions37⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields37 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 109])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 117])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 125])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨134217647, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values37 (logical : Nat → F) :
    (sourceExpressions37.map (Verification.environment logical)).toList = sourceFields37 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics37 (logical : Nat → F) :
    (sourceLookup37).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields37 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions37 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values37 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values37 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand38 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 63))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 71))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 79))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 9⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions38 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 126])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 134])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 142])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup38 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions38⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields38 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 126])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 134])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 142])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values38 (logical : Nat → F) :
    (sourceExpressions38.map (Verification.environment logical)).toList = sourceFields38 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics38 (logical : Nat → F) :
    (sourceLookup38).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields38 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions38 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values38 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values38 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand39 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 64))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 72))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 80))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 10⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions39 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 127])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 135])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 143])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup39 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions39⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields39 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 127])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 135])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 143])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values39 (logical : Nat → F) :
    (sourceExpressions39.map (Verification.environment logical)).toList = sourceFields39 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics39 (logical : Nat → F) :
    (sourceLookup39).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields39 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions39 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values39 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values39 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand40 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 65))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 73))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 81))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 11⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions40 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 128])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 136])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 144])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup40 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions40⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields40 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 128])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 136])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 144])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values40 (logical : Nat → F) :
    (sourceExpressions40.map (Verification.environment logical)).toList = sourceFields40 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics40 (logical : Nat → F) :
    (sourceLookup40).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields40 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions40 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values40 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values40 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand41 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 66))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 74))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 82))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 12⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions41 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 129])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 137])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 145])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup41 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions41⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields41 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 129])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 137])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 145])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values41 (logical : Nat → F) :
    (sourceExpressions41.map (Verification.environment logical)).toList = sourceFields41 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics41 (logical : Nat → F) :
    (sourceLookup41).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields41 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions41 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values41 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values41 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand42 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 67))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 75))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 83))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 13⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions42 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 130])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 138])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 146])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup42 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions42⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields42 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 130])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 138])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 146])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values42 (logical : Nat → F) :
    (sourceExpressions42.map (Verification.environment logical)).toList = sourceFields42 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics42 (logical : Nat → F) :
    (sourceLookup42).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields42 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions42 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values42 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values42 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand43 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 68))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 76))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 84))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 14⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions43 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 131])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 139])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 147])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup43 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions43⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields43 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 131])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 139])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 147])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values43 (logical : Nat → F) :
    (sourceExpressions43.map (Verification.environment logical)).toList = sourceFields43 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics43 (logical : Nat → F) :
    (sourceLookup43).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields43 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions43 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values43 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values43 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand44 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 69))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 77))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 85))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 15⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions44 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 132])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 140])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 148])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup44 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions44⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields44 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 132])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 140])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 148])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values44 (logical : Nat → F) :
    (sourceExpressions44.map (Verification.environment logical)).toList = sourceFields44 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics44 (logical : Nat → F) :
    (sourceLookup44).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields44 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions44 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values44 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values44 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand45 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 70))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 78))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 86))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 16⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions45 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 133])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 141])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 149])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup45 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions45⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields45 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 133])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 141])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 149])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values45 (logical : Nat → F) :
    (sourceExpressions45.map (Verification.environment logical)).toList = sourceFields45 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics45 (logical : Nat → F) :
    (sourceLookup45).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields45 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions45 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values45 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values45 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand46 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 87))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 95))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 103))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 17⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions46 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 150])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 158])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 166])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup46 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions46⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields46 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 150])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 158])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 166])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values46 (logical : Nat → F) :
    (sourceExpressions46.map (Verification.environment logical)).toList = sourceFields46 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics46 (logical : Nat → F) :
    (sourceLookup46).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields46 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions46 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values46 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values46 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand47 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 88))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 96))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 104))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 18⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions47 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 151])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 159])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 167])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup47 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions47⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields47 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 151])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 159])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 167])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values47 (logical : Nat → F) :
    (sourceExpressions47.map (Verification.environment logical)).toList = sourceFields47 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics47 (logical : Nat → F) :
    (sourceLookup47).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields47 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions47 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values47 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values47 logical).trans same⟩


end Airbender.Compiler.LegacyCompleteness.Lookups

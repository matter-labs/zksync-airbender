module
public import Proven.Compiler.LegacyCompleteness.Setup
public import Proven.KernelRfl

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- One actual resolved primitive operand. -/
noncomputable def operand60 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 117))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 125))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 133))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 31⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions60 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 180])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 188])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 196])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup60 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions60⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields60 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 180])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 188])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 196])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values60 (logical : Nat → F) :
    (sourceExpressions60.map (Verification.environment logical)).toList = sourceFields60 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics60 (logical : Nat → F) :
    (sourceLookup60).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields60 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions60 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values60 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values60 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand61 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 118))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 126))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 134))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨402653101, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 32⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions61 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 181])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 189])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 197])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup61 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions61⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields61 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 181])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 189])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 197])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨402653101, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values61 (logical : Nat → F) :
    (sourceExpressions61.map (Verification.environment logical)).toList = sourceFields61 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics61 (logical : Nat → F) :
    (sourceLookup61).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields61 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions61 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values61 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values61 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand62 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 135))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 143))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 151))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 33⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions62 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 198])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 206])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 214])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup62 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions62⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields62 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 198])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 206])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 214])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values62 (logical : Nat → F) :
    (sourceExpressions62.map (Verification.environment logical)).toList = sourceFields62 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics62 (logical : Nat → F) :
    (sourceLookup62).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields62 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions62 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values62 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values62 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand63 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 136))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 144))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 152))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 34⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions63 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 199])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 207])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 215])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup63 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions63⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields63 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 199])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 207])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 215])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values63 (logical : Nat → F) :
    (sourceExpressions63.map (Verification.environment logical)).toList = sourceFields63 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics63 (logical : Nat → F) :
    (sourceLookup63).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields63 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions63 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values63 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values63 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand64 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 137))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 145))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 153))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 35⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions64 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 200])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 208])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 216])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup64 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions64⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields64 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 200])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 208])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 216])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values64 (logical : Nat → F) :
    (sourceExpressions64.map (Verification.environment logical)).toList = sourceFields64 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics64 (logical : Nat → F) :
    (sourceLookup64).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields64 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions64 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values64 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values64 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand65 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 138))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 146))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 154))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 36⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions65 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 201])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 209])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 217])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup65 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions65⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields65 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 201])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 209])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 217])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values65 (logical : Nat → F) :
    (sourceExpressions65.map (Verification.environment logical)).toList = sourceFields65 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics65 (logical : Nat → F) :
    (sourceLookup65).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields65 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions65 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values65 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values65 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand66 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 139))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 147))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 155))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 37⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions66 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 202])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 210])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 218])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup66 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions66⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields66 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 202])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 210])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 218])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values66 (logical : Nat → F) :
    (sourceExpressions66.map (Verification.environment logical)).toList = sourceFields66 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics66 (logical : Nat → F) :
    (sourceLookup66).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields66 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions66 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values66 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values66 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand67 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 140))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 148))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 156))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 38⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions67 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 203])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 211])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 219])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup67 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions67⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields67 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 203])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 211])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 219])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values67 (logical : Nat → F) :
    (sourceExpressions67.map (Verification.environment logical)).toList = sourceFields67 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics67 (logical : Nat → F) :
    (sourceLookup67).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields67 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions67 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values67 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values67 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand68 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 141))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 149))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 157))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 39⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions68 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 204])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 212])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 220])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup68 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions68⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields68 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 204])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 212])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 220])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values68 (logical : Nat → F) :
    (sourceExpressions68.map (Verification.environment logical)).toList = sourceFields68 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics68 (logical : Nat → F) :
    (sourceLookup68).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields68 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions68 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values68 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values68 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand69 : NativeLookups.Operand := ⟨.one, .vector ⟨#[⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 142))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 150))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨268435454, by decide⟩⟩, (.BaseLayerWitness 158))], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[], ⟨⟨0, by decide⟩⟩⟩, ⟨#[(⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 0)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 1)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 2)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 3)), (⟨⟨671088555, by decide⟩⟩, (.BaseLayerWitness 4)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 5)), (⟨⟨1073741816, by decide⟩⟩, (.BaseLayerWitness 6))], ⟨⟨0, by decide⟩⟩⟩], 40⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions69 : Vector (Airbender.Expression F) 8 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 205])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 213])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 221])]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)]), Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup69 : Lookup F := ⟨(LegacyCompleteness.Setup.setupTable).toRaw, sourceExpressions69⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields69 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 205])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 213])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨268435454, by decide⟩⟩, .Var 221])])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩)])).eval (Verification.environment logical), (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 63]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 64]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 65]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 66]), (.Product #[.Constant ⟨⟨671088555, by decide⟩⟩, .Var 67]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 68]), (.Product #[.Constant ⟨⟨1073741816, by decide⟩⟩, .Var 69])])).eval (Verification.environment logical)]

theorem source_values69 (logical : Nat → F) :
    (sourceExpressions69.map (Verification.environment logical)).toList = sourceFields69 logical := by kernel_rfl

/-- The reviewed query and public native table have the same members. -/
theorem source_semantics69 (logical : Nat → F) :
    (sourceLookup69).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields69 logical = LegacyCompleteness.rows 0 index := by
  have equivalent := LegacyCompleteness.Setup.generic_lookup_refinement sourceExpressions69 logical
  constructor
  · intro accepted
    obtain ⟨index, same⟩ := equivalent.mp accepted
    exact ⟨index, (source_values69 logical).symm.trans same⟩
  · rintro ⟨index, same⟩
    exact equivalent.mpr ⟨index, (source_values69 logical).trans same⟩

/-- One actual resolved primitive operand. -/
noncomputable def operand70 : NativeLookups.Operand := ⟨.one, .scalar ⟨⟨#[(⟨⟨16777216, by decide⟩⟩, (.BaseLayerMemory 8))], ⟨⟨0, by decide⟩⟩⟩, 29⟩⟩

/-- The retained logical expressions of the same query. -/
noncomputable def sourceExpressions70 : Vector (Airbender.Expression F) 1 := #v[Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨16777216, by decide⟩⟩, .Var 13])])]

/-- The query uses its reviewed source table. -/
noncomputable def sourceLookup70 : Lookup F := ⟨(Trace.timestampTable).toRaw, sourceExpressions70⟩

/-- Evaluated source fields retain their complete order. -/
noncomputable def sourceFields70 (logical : Nat → F) : List F := [(Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨16777216, by decide⟩⟩, .Var 13])])).eval (Verification.environment logical)]

theorem source_values70 (logical : Nat → F) :
    (sourceExpressions70.map (Verification.environment logical)).toList = sourceFields70 logical := by kernel_rfl

/-- The reviewed scalar query and public native range have the same members. -/
theorem source_semantics70 (logical : Nat → F) :
    (sourceLookup70).Contains (Verification.environment logical) ↔
      ∃ index, sourceFields70 logical = LegacyCompleteness.rows 2 index := by
  simpa only [sourceLookup70, sourceExpressions70, sourceFields70, Trace.timestampLookup] using
    LegacyCompleteness.Setup.timestamp_refinement (Import.expression (.Sum #[(.Constant ⟨⟨0, by decide⟩⟩), (.Product #[.Constant ⟨⟨16777216, by decide⟩⟩, .Var 13])])) logical


end Airbender.Compiler.LegacyCompleteness.Lookups

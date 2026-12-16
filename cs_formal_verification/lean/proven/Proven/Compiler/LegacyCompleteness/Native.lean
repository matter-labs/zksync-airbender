module
public import Human.Compiler.LegacyCompleteness
public import Proven.Compiler.LegacyCompleteness.Source
public import Proven.Compiler.LegacyCompleteness.Lookups
public import Proven.Compiler.LegacyCompleteness.SelectorChecks
public import Proven.Compiler.LegacyCompleteness.Tables

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
open NativeArithmetic Arithmetic NonVacuous NonVacuous.KeccakSpan Trace
set_option warningAsError true
set_option maxRecDepth 32768

noncomputable def ofExtension (logical : Nat → F) (active : logical 0 = 1)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (Keccak.clockConstraints (Keccak.setupTable Keccak.Controller.rows)))
    (extension : ∃ physical, NativeArithmetic.Holds Captures.Keccak.imported.circuit physical ∧
      NativeArithmetic.PlacementAgreement Captures.Keccak.imported.circuit physical logical) : Certificate := by
  let physical := Classical.choose extension
  have facts := Classical.choose_spec extension
  refine ⟨logical,physical,Lookups.selectors,?_,?_,metadata,?_,active⟩
  · kernel_exact facts.1
  · kernel_exact facts.2
  · kernel_exact Lookups.arguments_of_description physical logical facts.2 holds


noncomputable def native (x : RowInput)
    (reads : ∀ lane < 6, ∀ j < 4, x.read lane j < 65536)
    (pointer : x.pointer.lo < 65536 ∧ x.pointer.hi < 65536 ∧ x.pointer.lo%256 = 0)
    (aligned : x.invocation%4 = 1) (fits : x.invocation+2 < 524288*524288)
    (previous : ∀ j < 14, x.previous j < x.invocation+2) : Certificate := by
  have holds := Clock.holds x reads pointer aligned fits previous
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have equations := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  have extension := NativeExtension.Keccak.native_of_equations (Keccak.setupTable Keccak.Controller.rows) (Clock.assignment x) (by
    intro e member
    exact equations e member)
  exact ofExtension (Clock.assignment x) rfl holds extension

end Airbender.Compiler.LegacyCompleteness

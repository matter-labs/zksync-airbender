module
public import Proven.Compiler.CPUCompleteness.Shift.Matching

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal assembly only: architectural builders supply both the source
    certificate and the actual public decoder row. -/
noncomputable def buildNative (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (setup : Table F (fields 10)) (logical : Nat → F)
    (compatible : Compatible mode logical)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (fixed : ∀ slot, ∃ index, fixedFields mode logical slot =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index)
    (decoder : ∃ index, CPUWitnesses.ShiftBinop.sourceFields8 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index) :
    ProgramLogicalRowCertificate (NativePublicSetup.rows initial program) := by
  have equations : ∀ e ∈ Airbender.Compiler.CPUCompleteness.Shift.source,
      e.eval (Verification.environment logical) = 0 :=
    (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  have extended := native_of_unified_equations mode logical compatible equations
  let physical := Classical.choose extended
  have facts := Classical.choose_spec extended
  exact {
    row := ⟨.shiftBinop,project mode logical⟩
    physical := physical
    arithmetic := facts.1
    placement := facts.2
    lookups := arguments initial program mode setup logical physical facts.2 core clocks fixed decoder
    active := by cases mode <;> rfl }

theorem certificate_row (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (setup : Table F (fields 10)) (logical : Nat → F)
    (compatible : Compatible mode logical)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (fixed : ∀ slot, ∃ index, fixedFields mode logical slot =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index)
    (decoder : ∃ index, CPUWitnesses.ShiftBinop.sourceFields8 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index) :
    (buildNative initial program mode setup logical compatible core clocks fixed decoder).row =
      (⟨.shiftBinop,project mode logical⟩ : Row babyBearModulus PooledFamily) := rfl

end Airbender.Compiler.CPUCompleteness.Shift

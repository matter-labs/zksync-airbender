module
public import Proven.Compiler.CPUCompleteness.WordMemory.Matching

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal assembly only: architectural builders supply both the source
    certificate and the actual public decoder row. -/
noncomputable def buildNative (initial : RV.State) (program : List RVMachineProgramEntry)
    (setup : Table F (fields 10)) (logical : Nat → F)
    (active : logical 4 = 1) (inactive : ∀ i, 10 ≤ i → i < 28 → logical i = 0)
    (partition : logical 28 = 1-logical 29)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (rom : ∃ index, CPUWitnesses.WordMemory.sourceFields12 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index)
    (decoder : ∃ index, CPUWitnesses.WordMemory.sourceFields8 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index) :
    ProgramLogicalRowCertificate (NativePublicSetup.rows initial program) := by
  have equations : ∀ e ∈ Airbender.Compiler.CPUCompleteness.WordMemory.source,
      e.eval (Verification.environment logical) = 0 :=
    (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  have extended := native_of_unified_equations logical active inactive partition equations
  let physical := Classical.choose extended
  have facts := Classical.choose_spec extended
  exact {
    row := ⟨.wordMemory,project logical⟩
    physical := physical
    arithmetic := facts.1
    placement := facts.2
    lookups := arguments initial program setup logical physical facts.2 core clocks rom decoder
    active := rfl }

theorem certificate_row (initial : RV.State) (program : List RVMachineProgramEntry)
    (setup : Table F (fields 10)) (logical : Nat → F)
    (active : logical 4 = 1) (inactive : ∀ i, 10 ≤ i → i < 28 → logical i = 0)
    (partition : logical 28 = 1-logical 29)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (rom : ∃ index, CPUWitnesses.WordMemory.sourceFields12 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index)
    (decoder : ∃ index, CPUWitnesses.WordMemory.sourceFields8 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index) :
    (buildNative initial program setup logical active inactive partition core clocks rom decoder).row =
      (⟨.wordMemory,project logical⟩ : Row babyBearModulus PooledFamily) := rfl

end Airbender.Compiler.CPUCompleteness.WordMemory

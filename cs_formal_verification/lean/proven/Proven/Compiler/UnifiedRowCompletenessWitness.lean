module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.UnifiedRowCompleteness
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row
public import Proven.Trace.Construction.ProgramImage

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness.Witness
open NativeArithmetic
open UnifiedReduced.Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- A fetched ADD x0 row crosses both PC and clock limb boundaries; all three
    accesses alias x0 and carry their actual within-row predecessor clocks. -/
def before : RV.State where
  pc := 65532
  regFile _ := 0
  mem _ := 0
  rom address := if address = 65532 then 0x33 else 0

def previous : Fin 3 → Nat := ![0,524284,524285]

def logical : Nat → F := (Nop.parameters before 524284 previous).frame.apply Nop.assignment

def entry : Trace.RVMachineProgramEntry :=
  ⟨65532,0x33,⟨.unified,0,0,0,⟨0,0⟩,1,0⟩⟩

def program : List Trace.RVMachineProgramEntry := [entry]

theorem entry_built : Trace.rvMachineProgramEntryWith .unified before 65532 = some entry := by
  kernel_rfl

theorem program_image : Trace.rvMachineProgramImage .unified before [65532] = some program := by
  simp only [Trace.rvMachineProgramImage, List.filterMap_cons, entry_built,
    List.filterMap_nil, program]

theorem holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
    (UnifiedReduced.clockConstraints (UnifiedReduced.Setup.tableRV before)) := by
  apply Nop.source_holds (Nop.parameters before 524284 previous) (profile := .babyBear)
    (rom := Trace.ROM.wordsRV before)
  · decide
  · decide
  · decide
  · intro i
    fin_cases i <;> decide

def decoded : DecoderWitness program logical where
  entry := entry
  family := rfl
  bounded := by change 65532 < 4194304; decide
  slot := by kernel_rfl
  query := by kernel_rfl

theorem public_bound : NativePublicSetup.Bound before program (NativePublicSetup.rows before program) where
  binding := rfl
  fits := by change 1 ≤ 1048576; decide
  mask other member := by
    have same : other = entry := by simpa only [program,List.mem_singleton] using member
    subst other
    exact Or.inl ⟨by decide,by decide⟩
  omitted other member index missing := by
    have same : other = entry := by simpa only [program,List.mem_singleton] using member
    subst other
    rw [NativePublicSetup.Metadata.columns_binding] at missing
    fin_cases index <;> norm_num [entry,NativePublicSetup.Metadata.columns,NativePublicSetup.Metadata.hasFunct3] at missing

/-- The complete actual native row is constructed from the architectural words
    and public program, with scalar, lookup, placement and activation evidence. -/
theorem native_row : ∃ cert : UnifiedLogicalRowCertificate (NativePublicSetup.rows before program),
    cert.row = ⟨.machine,logical⟩ ∧ cert.row.assignment 4 = 1 := by
  exact ⟨row before program logical holds decoded (by rfl), rfl, rfl⟩

end Airbender.Compiler.CPUWitnesses.Unified.Completeness.Witness

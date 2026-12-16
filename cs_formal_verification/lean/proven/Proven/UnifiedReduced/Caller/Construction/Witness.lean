module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Caller.Construction.Native
public import Proven.UnifiedReduced.Caller.Construction.Memory
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction.Witness
open Trace Trace.Construction Compiler
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile reg := if reg = 11 then 32 else if reg = 12 then 128 else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x7ca01073#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem _ := 0

def after : RV.State := (RV.stepAt RV.ROM_END before).getD before

def image : TimedMemory.Image := fun _ => (0,0)

def program : List RVMachineProgramEntry := [entry before .bigint]

theorem fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate .bigint) := by kernel_rfl

theorem stepped : RV.stepAt RV.ROM_END before = some after := by kernel_rfl

theorem program_image : rvMachineProgramImage .unified before [before.pc] = some program := by kernel_rfl

theorem history : TimedMemory.Before image 524284 := by intro cell; change 0 < 524284; decide

/-- A nonempty native caller crosses PC and clock limb boundaries, retains the
    full bigint CSR and makes its actual invocation request. -/
theorem native_row : ∃ cert : UnifiedLogicalRowCertificate (NativePublicSetup.rows before program),
    cert.row = ⟨.machine,logical before image 524284 .bigint⟩ ∧ cert.row.assignment 18 = 1 ∧
      cert.row.assignment 32 = 0 ∧ cert.row.assignment 33 = 1 ∧
      Caller.request cert.row.assignment = ⟨0x7ca,Clock.encode 524285⟩ := by
  let cert := native before after before image 524284 .bigint [before.pc] program (by decide) fetched stepped
    history (by change 65532+4 < 4294967296; decide) (by decide) (by decide) rfl program_image List.mem_cons_self
  refine ⟨cert,rfl,rfl,?_,?_,?_⟩
  · kernel_rfl
  · kernel_rfl
  · exact request before image 524284 .bigint (by decide)

end Airbender.UnifiedReduced.Caller.Construction.Witness

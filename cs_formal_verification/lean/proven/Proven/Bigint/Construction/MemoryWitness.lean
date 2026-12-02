module
import all Mathlib.Data.List.Sort
public import Proven.Bigint.Construction.MemoryBinding
public import Proven.Trace.Construction.CellInitial
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Bigint.Construction.MemoryFrame.Witness
open Arithmetic Trace Trace.Construction
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile reg := if reg = 11 then 128 else if reg = 12 then 192 else 0
  rom _ := 0
  mem _ := 0

def image : TimedMemory.Image := CellInitial.initialImage before

def cells : List Cell := (List.finRange 19).map (locations (config image .copy true))

theorem aligned : ∀ cell ∈ cells, cell.Aligned := by
  have actual (i : Fin 19) : (locations (config image .copy true) i).Aligned := by
    fin_cases i <;> dsimp [locations,NonVacuous.Blake2GSpan.ramCell,Cell.Aligned] <;> decide +kernel
  intro cell member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  exact actual i

theorem distinct : ((List.finRange 19).map (locations (config image .copy true))).Nodup := by decide +kernel

theorem history : TimedMemory.Before image 524289 := by
  intro cell
  change 0 < 524289
  decide

theorem valid : Valid (input image 524289 .copy true) :=
  input_valid image 524289 .copy true (by decide +kernel) (by decide +kernel) (by decide) (by decide) history

/-- A positive native worker certificate and a real guest call, with a nonzero
    high clock limb, are constructed from the actual architectural RAM image. -/
theorem native_and_call : ∃ cert : Compiler.WorkerCertificate,
    cert.family = .bigint ∧ cert.assignment 2 = 1 ∧ ∃ next, RV.exec before (.delegate .bigint) = some next := by
  obtain ⟨next,step,_⟩ := executes image 524289 .copy true cells before
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) history distinct
    (CellInitial.consistent cells before aligned) aligned
    (fun i => List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  refine ⟨Construction.native (input image 524289 .copy true) valid,rfl,?_,next,step⟩
  kernel_rfl

end Airbender.Bigint.Construction.MemoryFrame.Witness

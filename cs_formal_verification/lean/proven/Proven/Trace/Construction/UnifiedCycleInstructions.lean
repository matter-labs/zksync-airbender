module
public import Proven.Trace.Construction.WorkerDomain
public import Proven.Trace.Construction.FieldInstructions
public import Proven.Trace.Construction.UnifiedCycle

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedCycle
open Arithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

inductive Instruction where
  | ordinary (spec : CellRow.Instruction)
  | call (spec : WorkerDomain.Spec)

def Instruction.instruction : Instruction → RV.Instr
  | .ordinary spec => spec.instruction
  | .call spec => .delegate spec.kind

def Instruction.Covered (spec : Instruction) (cells : List Cell) (before : RV.State) : Prop :=
  match spec with
  | .ordinary spec => spec.Covered cells before
  | .call spec => spec.Admissible cells before

def Supported (cells : List Cell) (before : RV.State) : Prop :=
  ∃ spec : Instruction, RV.decode (RV.read before.rom before.pc 4) = some spec.instruction ∧ spec.Covered cells before

noncomputable def instruction (spec : Instruction) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat)
    (consistent : CellUpdate.Consistent cells before image) (registers : ∀ reg, Cell.register reg ∈ cells)
    (covered : spec.Covered cells before) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time) (pcFits : before.pc.toNat+4 < 4294967296)
    (aligned : time%4 = 0) (fits : time+4 < 524288*524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some spec.instruction)
    (stepped : RV.stepAt RV.ROM_END before = some after) : Certificate cells before after image time := by
  cases spec with
  | ordinary spec => exact .ordinary (FieldRow.instruction spec .babyBear cells before after image time
      consistent registers covered cellsAligned history pcFits aligned fits fetched stepped)
  | call spec =>
    let worker := spec.invocation cells before after image time covered consistent cellsAligned registers history aligned fits fetched stepped
    have kind : worker.kind = spec.kind := spec.invocation_kind cells before after image time covered consistent cellsAligned
      registers history aligned fits fetched stepped
    refine .call worker (by rw [kind]; exact fetched) history pcFits aligned fits ?_
    have read := consistent (.register 0) (registers 0)
    have actual : (0 : BitVec 32) = (image (.register 0)).2 := Option.some.inj read
    exact actual.symm

end Airbender.Trace.Construction.UnifiedCycle

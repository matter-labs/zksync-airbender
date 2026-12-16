module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.FieldRow
public import Proven.UnifiedReduced.Modular.FrameConstruction.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.Binary.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.Rotate.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.Shift.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.Comparison.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.Control.FieldRow

public import Proven.Trace.Construction.CellInstructions

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Follow the architectural instruction grammar in either captured host. -/
noncomputable def registerInstruction (spec : RegisterRow.Instruction) (profile : Standard.Profile)
    (cells : List Cell) (before after : RV.State) (image : TimedMemory.Image) (time : Nat)
    (consistent : CellUpdate.Consistent cells before image)
    (registers : ∀ r, Cell.register r ∈ cells) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some spec.instruction)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    Certificate profile cells before after image time := by
  cases spec with
  | arithmetic mode rd rs1 rs2 immediate =>
    exact Standard.Construction.Arithmetic.buildFieldRow profile cells before after image time mode rd rs1 rs2 immediate
      consistent registers cellsAligned history pcFits aligned fits fetched stepped
  | control mode rd rs1 rs2 offset =>
    exact Standard.Construction.Control.buildFieldRow profile cells before after image time mode rd rs1 rs2 offset
      consistent registers cellsAligned history pcFits aligned fits fetched stepped
  | comparison mode rd rs1 rs2 immediate =>
    exact Standard.Construction.Comparison.buildFieldRow profile cells before after image time mode rd rs1 rs2 immediate
      consistent registers cellsAligned history pcFits aligned fits fetched stepped
  | shift mode rd rs1 rs2 immediate =>
    exact Standard.Construction.Shift.buildFieldRow profile cells before after image time mode rd rs1 rs2 immediate
      consistent registers cellsAligned history pcFits aligned fits fetched stepped
  | xorRotate kind rd rs1 =>
    exact Standard.Construction.Rotate.buildFieldRow profile cells before after image time kind rd rs1
      consistent registers cellsAligned history pcFits aligned fits fetched stepped
  | binaryImmediate mode rd rs1 immediate =>
    exact Standard.Construction.BinaryImmediate.buildFieldRow profile cells before after image time mode rd rs1 immediate
      consistent registers cellsAligned history pcFits aligned fits fetched stepped
  | binary mode rd rs1 rs2 =>
    exact Standard.Construction.Binary.buildFieldRow profile cells before after image time mode rd rs1 rs2
      consistent registers cellsAligned history pcFits aligned fits fetched stepped
  | modular op rd rs1 rs2 =>
    exact Modular.FrameConstruction.buildFieldRow profile cells before after image time op rd rs1 rs2
      consistent registers cellsAligned history pcFits aligned fits fetched stepped

end Airbender.Trace.Construction.FieldRow

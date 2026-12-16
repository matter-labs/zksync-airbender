module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.RowCertificate
public import Proven.UnifiedReduced.Modular.FrameConstruction.RowCertificate
public import Proven.UnifiedReduced.Standard.Construction.Binary.RowCertificate
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.RowCertificate
public import Proven.UnifiedReduced.Standard.Construction.Rotate.RowCertificate
public import Proven.UnifiedReduced.Standard.Construction.Shift.RowCertificate
public import Proven.UnifiedReduced.Standard.Construction.Comparison.RowCertificate
public import Proven.UnifiedReduced.Standard.Construction.Control.RowCertificate

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Architectural instruction data for the currently constructed arithmetic
    families. Neither this type nor its decoding predicate refers to circuits. -/
inductive Instruction where
  | arithmetic (mode : Standard.Construction.Arithmetic.Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32)
  | control (mode : Standard.Construction.Control.Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
  | comparison (mode : Standard.Construction.Comparison.Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32)
  | shift (mode : Standard.Construction.Shift.Mode) (rd rs1 rs2 : RV.Reg) (immediate : Fin 32)
  | xorRotate (kind : Fin 4) (rd rs1 : RV.Reg)
  | binaryImmediate (mode : Standard.Construction.Binary.Mode) (rd rs1 : RV.Reg) (immediate : BitVec 32)
  | binary (mode : Standard.Construction.Binary.Mode) (rd rs1 rs2 : RV.Reg)
  | modular (op : AddSub.Modular.Opcode) (rd rs1 rs2 : RV.Reg)

def Instruction.instruction : Instruction → RV.Instr
  | .arithmetic mode rd rs1 rs2 immediate => mode.instruction rd rs1 rs2 immediate
  | .control mode rd rs1 rs2 offset => mode.instruction rd rs1 rs2 offset
  | .comparison mode rd rs1 rs2 immediate => mode.instruction rd rs1 rs2 immediate
  | .shift mode rd rs1 rs2 immediate => mode.instruction rd rs1 rs2 immediate
  | .xorRotate kind rd rs1 => Standard.Construction.Rotate.instruction kind rd rs1
  | .binaryImmediate mode rd rs1 immediate => Standard.Construction.BinaryImmediate.instruction mode rd rs1 immediate
  | .binary mode rd rs1 rs2 => mode.instruction rd rs1 rs2
  | .modular op rd rs1 rs2 => .mop op.rvOp rd rs1 rs2

def DecodedInstruction (before : RV.State) : Prop :=
  ∃ spec : Instruction, RV.decode (RV.read before.rom before.pc 4) = some spec.instruction

noncomputable def Instruction.buildRow (spec : Instruction) (before : RV.State)
    (image : TimedMemory.Image) (time : Nat)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some spec.instruction)
    (after : RV.State) (stepped : Proth120.step before = some after) :
    Certificate before image time := by
  cases spec with
  | arithmetic mode rd rs1 rs2 immediate =>
    exact Standard.Construction.Arithmetic.buildRow before image time mode rd rs1 rs2 immediate
      consistent history pcFits aligned fits fetched
  | control mode rd rs1 rs2 offset =>
    exact Standard.Construction.Control.buildRow before image time mode rd rs1 rs2 offset
      consistent history pcFits aligned fits fetched after stepped
  | comparison mode rd rs1 rs2 immediate =>
    exact Standard.Construction.Comparison.buildRow before image time mode rd rs1 rs2 immediate
      consistent history pcFits aligned fits fetched
  | shift mode rd rs1 rs2 immediate =>
    exact Standard.Construction.Shift.buildRow before image time mode rd rs1 rs2 immediate
      consistent history pcFits aligned fits fetched
  | xorRotate kind rd rs1 =>
    exact Standard.Construction.Rotate.buildRow before image time kind rd rs1
      consistent history pcFits aligned fits fetched
  | binaryImmediate mode rd rs1 immediate =>
    exact Standard.Construction.BinaryImmediate.buildRow before image time mode rd rs1 immediate
      consistent history pcFits aligned fits fetched
  | binary mode rd rs1 rs2 =>
    exact Standard.Construction.Binary.buildRow before image time mode rd rs1 rs2
      consistent history pcFits aligned fits fetched
  | modular op rd rs1 rs2 =>
    exact Modular.FrameConstruction.buildRow before image time op rd rs1 rs2
      consistent history pcFits aligned fits fetched

end Airbender.Trace.Construction.RegisterRow

module
public import Proven.Trace.Construction.CellRegisters
public import Proven.UnifiedReduced.Standard.Construction.CSR.Conditions
public import Proven.Trace.Construction.RegisterInstructions
public import Proven.UnifiedReduced.Standard.Construction.Memory.CellCertificate
public import Proven.UnifiedReduced.Standard.Construction.Memory.Conditions

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

inductive Instruction where
  | register (spec : RegisterRow.Instruction)
  | csr (read : Bool) (r : RV.Reg)
  | memory (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)

def Instruction.instruction : Instruction → RV.Instr
  | .register spec => spec.instruction
  | .csr read r => Standard.Construction.CSR.instruction read r
  | .memory store rd rs1 rs2 offset => Standard.Construction.Memory.instruction store rd rs1 rs2 offset

def Instruction.Covered (cells : List Cell) (before : RV.State) : Instruction → Prop
  | .register _ => True
  | .csr _ r => r ≠ 0
  | .memory store rd rs1 _ offset =>
    store = false ∧ rd = 0 ∨ .ram (Standard.Construction.Memory.addressWord before rs1 offset) ∈ cells

def Supported (cells : List Cell) (before : RV.State) : Prop :=
  ∃ spec : Instruction, RV.decode (RV.read before.rom before.pc 4) = some spec.instruction ∧ spec.Covered cells before

noncomputable def Instruction.buildRow (spec : Instruction) (cells : List Cell) (before : RV.State)
    (image : TimedMemory.Image) (time : Nat)
    (consistent : CellUpdate.Consistent cells before image) (registers : ∀ r, Cell.register r ∈ cells)
    (covered : spec.Covered cells before) (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some spec.instruction)
    (after : RV.State) (stepped : Proth120.step before = some after) : Certificate cells before image time := by
  have regConsistent := register_consistent cells before image consistent registers
  cases spec with
  | register spec =>
    exact ofRegister (spec.buildRow before image time regConsistent history pcFits aligned fits fetched after stepped) registers
  | csr read r =>
    exact Standard.Construction.CSR.buildCellRow cells before image time read r (before.input.headD 0)
      covered regConsistent registers history pcFits aligned fits fetched
      (Standard.Construction.CSR.head before after read r fetched stepped)
  | memory store rd rs1 rs2 offset =>
    by_cases discard : store = false ∧ rd = 0
    · obtain ⟨rfl, rfl⟩ := discard
      exact ofRegister (Standard.Construction.Nop.buildRow before image time
        (Standard.Construction.Memory.instruction false 0 rs1 rs2 offset) regConsistent history pcFits aligned fits
        fetched (by rfl)) registers
    · have nonzero : store = false → rd ≠ 0 := by tauto
      have ram : Cell.ram (Standard.Construction.Memory.addressWord before rs1 offset) ∈ cells :=
        (show (store = false ∧ rd = 0) ∨ _ from covered).resolve_left discard
      have inside : ∀ i, Standard.Construction.Memory.ports before store rd rs1 rs2 offset i ∈ cells := by
        intro i
        fin_cases i
        · exact registers _
        · cases store
          · exact ram
          · exact registers _
        · cases store
          · exact registers _
          · exact ram
      have semantic := Standard.Construction.Memory.conditions before after store rd rs1 rs2 offset
        (Standard.Construction.Memory.memoryWord before image rs1 offset) nonzero fetched stepped
      exact Standard.Construction.Memory.buildCellRow cells before image time store rd rs1 rs2 offset nonzero
        consistent inside history pcFits aligned fits fetched semantic.1 semantic.2

end Airbender.Trace.Construction.CellRow

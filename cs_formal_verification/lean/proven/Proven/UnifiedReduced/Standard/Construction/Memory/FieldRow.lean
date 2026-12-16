module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Memory.FieldBindings
public import Proven.UnifiedReduced.Standard.Construction.Memory.FieldConditions
public import Proven.Trace.Construction.FieldOrdinary

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem ordinary_fields (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : store = false → rd ≠ 0) :
    UnifiedReduced.rvDecoderFields (instruction store rd rs1 rs2 offset) = some (fields store rd rs1 rs2 offset) := by
  cases store
  · have nz := nonzero rfl
    simp only [instruction, rvDecoderFields, rvNopWrite, rvWordFields,
      nz, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rfl

/-- Construct tracked LW/SW ports, including ROM shadow-memory refresh. -/
noncomputable def buildFieldRow (profile : Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : store = false → rd ≠ 0)
    (consistent : CellUpdate.Consistent cells before image)
    (inside : ∀ i, ports before store rd rs1 rs2 offset i ∈ cells)
    (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction store rd rs1 rs2 offset))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    FieldRow.Certificate profile cells before after image time := by
  let previous := CellSchedule.previous image time (ports before store rd rs1 rs2 offset)
  let w := logicalWith profile before time previous store rd rs1 rs2 offset (memoryWord before image rs1 offset)
  let value := output profile store (ROM.wordsRV before)
    (arguments before store rd rs1 rs2 offset (memoryWord before image rs1 offset))
  let target := BitVec.ofNat 32 (before.pc.toNat + 4)
  have conditions := conditions_field profile before after store rd rs1 rs2 offset
    (memoryWord before image rs1 offset) nonzero fetched stepped
  apply FieldRow.ofOrdinary profile cells before after image time rs1
    (secondCell before store rs1 rs2 offset) (thirdCell before store rd rs1 offset)
    value target w (fields store rd rs1 rs2 offset) (instruction store rd rs1 rs2 offset)
    consistent cellsAligned aligned (by omega) inside ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (ordinary_fields store rd rs1 rs2 offset nonzero) fetched stepped
  · intro equal
    cases store
    · exact (nonzero rfl (Cell.register.inj equal)).elim
    · cases equal
  · rfl
  · exact cell_columns_field profile cells before image time store rd rs1 rs2 offset consistent inside
  · rfl
  · change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
      Clock.encode (time + 4)⟩ : PCState.State profile.modulus) = _
    simp only [target,PCState.boundary,PCState.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pcFits,
      Airbender.Arithmetic.limbBase]
  · exact source_holds (parameters before time previous store rd rs1 rs2) pcFits aligned fits
      (CellSchedule.previous_earlier image time _ history) profile store
      (arguments before store rd rs1 rs2 offset (memoryWord before image rs1 offset))
      (ROM.wordsRV before) conditions.1 conditions.2
  · cases profile <;> cases store <;> kernel_rfl
  · rfl
  · rfl

end Airbender.UnifiedReduced.Standard.Construction.Memory

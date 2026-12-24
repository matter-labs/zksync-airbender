module
public import Proven.UnifiedReduced.Standard.Construction.Memory.CellBindings

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Construct every memory port from the tracked architectural image, including
    the shadow-RAM refresh when the guest load obtains its result from ROM. -/
noncomputable def buildCellRow (cells : List Trace.Cell) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : store = false → rd ≠ 0)
    (consistent : CellUpdate.Consistent cells before image)
    (inside : ∀ i, ports before store rd rs1 rs2 offset i ∈ cells)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction store rd rs1 rs2 offset))
    (wordAligned : address (arguments before store rd rs1 rs2 offset (memoryWord before image rs1 offset)) % 4 = 0)
    (writable : store = true → 8 * 65536 ≤ address (arguments before store rd rs1 rs2 offset (memoryWord before image rs1 offset))) :
    CellRow.Certificate cells before image time := by
  let previous := CellSchedule.previous image time (ports before store rd rs1 rs2 offset)
  exact {
    first := rs1
    second := secondCell before store rs1 rs2 offset
    third := thirdCell before store rd rs1 offset
    inside := inside
    value := output .proth120 store (Trace.ROM.wordsRV before)
      (arguments before store rd rs1 rs2 offset (memoryWord before image rs1 offset))
    target := BitVec.ofNat 32 (before.pc.toNat + 4)
    assignment := logical before time previous store rd rs1 rs2 offset (memoryWord before image rs1 offset)
    zero := by
      intro h
      cases store
      · exact (nonzero rfl (Trace.Cell.register.inj h)).elim
      · cases h
    active := rfl
    columns := cell_columns cells before image time store rd rs1 rs2 offset consistent inside
    start := rfl
    finish := by
      change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
        Clock.encode (time + 4)⟩ : PCState.State proth120Modulus) = _
      simp only [PCState.boundary, PCState.encode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pcFits,
        Airbender.Arithmetic.limbBase]
    response := by intro read; cases read
    native := CellRow.ordinary_native (by rfl) (native_row_exists before time previous store rd rs1 rs2 offset (memoryWord before image rs1 offset)
      nonzero pcFits aligned fits (CellSchedule.previous_earlier image time _ history) fetched wordAligned writable) }

end Airbender.UnifiedReduced.Standard.Construction.Memory

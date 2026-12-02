module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Bindings

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- CSR rows retain the supplied stream response and construct all register
    refreshes, including the two aliased zero-register ports. -/
noncomputable def buildCellRow (cells : List Trace.Cell) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (read : Bool) (r : RV.Reg) (response : BitVec 32) (nonzero : r ≠ 0)
    (consistent : ∀ reg, (image (.register reg)).2 = before.getReg reg)
    (inside : ∀ reg, Trace.Cell.register reg ∈ cells)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction read r))
    (head : read = true → before.input.head? = some response) :
    CellRow.Certificate cells before image time := by
  let regs := registers read r
  let previous := RegisterSchedule.previous image time regs
  refine {
    first := 0
    second := .register 0
    third := .register (if read then r else 0)
    inside := by intro i; fin_cases i <;> exact inside _
    value := value read response
    target := BitVec.ofNat 32 (before.pc.toNat + 4)
    assignment := logical before time previous read r response
    zero := ?_
    active := ?_
    columns := ?_
    start := ?_
    finish := ?_
    response := ?_
    native := ?_ }
  · cases read
    · intro _; rfl
    · intro same
      exact (nonzero (Trace.Cell.register.inj same)).elim
  · cases read <;> rfl
  · intro i member
    exact (register_columns before image time read r response consistent i member).trans
      (CellRow.register_columns image time regs (value read response) i member).symm
  · cases read <;> rfl
  · cases read <;>
      change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
        Clock.encode (time + 4)⟩ : PCState.State proth120Modulus) = _
    all_goals simp only [PCState.boundary, PCState.encode, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt pcFits, Airbender.Arithmetic.limbBase]
  · rw [read_flag]
    exact response_matches before time previous read r response head
  · rw [read_flag]
    obtain ⟨oldRows, physical, arithmetic, matched⟩ := native_row_exists before time previous read r response nonzero
      pcFits aligned fits (RegisterSchedule.previous_earlier image time regs history) fetched
    let rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before)) (Proth120.PublicDecode before read) :=
      CellRow.transportRows oldRows rfl (fun _ decoded => Or.inr decoded)
    exact ⟨rows, physical, arithmetic, matched⟩

end Airbender.UnifiedReduced.Standard.Construction.CSR

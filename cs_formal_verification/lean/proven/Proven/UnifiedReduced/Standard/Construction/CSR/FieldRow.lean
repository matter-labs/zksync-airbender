module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.CSR.FieldBindings
public import Proven.UnifiedReduced.Standard.Construction.CSR.FieldConditions
public import Proven.Trace.Construction.FieldRow
public import Proven.Trace.Construction.FieldSpecial

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- A successful CSR instruction supplies its actual input word and consumption. -/
noncomputable def buildFieldRow (profile : Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (read : Bool) (r : RV.Reg) (nonzero : r ≠ 0)
    (consistent : CellUpdate.Consistent cells before image) (covered : ∀ reg, Cell.register reg ∈ cells)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction read r))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    FieldRow.Certificate profile cells before after image time := by
  let response := before.input.headD 0
  let regs := registers read r
  let previous := RegisterSchedule.previous image time regs
  let w := logicalWith profile before time previous read r response
  let target := BitVec.ofNat 32 (before.pc.toNat + 4)
  let data : RVMachineDecoderData := ⟨.unified,0,0,(if read then r.toNat else 0),⟨0,0⟩,(if read then 256 else 1),0⟩
  have nonzeroReg : r ≠ 0#5 := nonzero
  have metadata : rvMachineDecoderFields .unified (instruction read r) = some data := by
    cases read <;> simp [data,instruction,rvMachineDecoderFields,rvMachineExtraFields,nonzeroReg,
      RVMachineConfig.arithmeticFamily]
  exact {
    first := 0
    second := .register 0
    third := .register (if read then r else 0)
    inside := by intro i; fin_cases i <;> exact covered _
    value := value read response
    target := target
    assignment := w
    zero := by
      cases read
      · intro _; rfl
      · intro equal; exact (nonzero (Cell.register.inj equal)).elim
    active := by cases read <;> rfl
    columns := by
      intro i member
      exact (register_columns_field profile before image time read r response
        (CellRow.register_consistent cells before image consistent covered) i member).trans
        (CellRow.register_columns image time regs (value read response) i member).symm
    start := by cases read <;> rfl
    finish := by
      cases read <;>
        change (⟨(((before.pc.toNat + 4) % 65536 : Nat),((before.pc.toNat + 4) / 65536 : Nat)),
          Clock.encode (time + 4)⟩ : PCState.State profile.modulus) = _
      all_goals simp only [target,PCState.boundary,PCState.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pcFits,
        Airbender.Arithmetic.limbBase]
    satisfies := by
      cases read
      · exact Nop.source_holds (parameters before time previous false r) pcFits aligned fits
          (RegisterSchedule.previous_earlier image time regs history) profile (ROM.wordsRV before)
      · exact source_holds (parameters before time previous true r) pcFits aligned fits
          (RegisterSchedule.previous_earlier image time regs history) profile (arguments before r response) (ROM.wordsRV before)
    entry := ⟨before.pc,RV.read before.rom before.pc 4,data⟩
    family := rfl
    built := FieldProgram.entry_built_metadata profile before after _ data metadata fetched stepped
    query := by cases profile <;> cases read <;> kernel_rfl
    read := read
    readFlag := by cases read <;> rfl
    noRequest := by cases read <;> rfl
    noSpecial5 := by
      intro bad
      have collision := Option.some.inj (fetched.symm.trans bad)
      cases read <;> simp [instruction] at collision
    response := by
      cases read
      · intro impossible; cases impossible
      · intro _
        change before.input.head? = some (WordEncoding.word (p := profile.modulus) response.toNat).toBitVec
        rw [WordEncoding.ofBitVec response,Arithmetic.Word.ofBitVec_roundtrip]
        exact head_field profile before after true r fetched stepped rfl
    agreement := by
      have exec := (FieldAgreement.execution profile before after _ fetched stepped).2.2
      have next : target = before.pc + 4 := by apply BitVec.eq_of_toNat_eq; simp [target]
      cases read
      · change some before.nextInstr = some after at exec
        obtain rfl := Option.some.inj exec
        have unchanged : CellUpdate.update before (.register 0) 0 = before := by
          simp [CellUpdate.update,Cell.readRV,RV.State.getReg]
        change RV.Same before.nextInstr {CellUpdate.update before (.register 0) 0 with pc := target,input := before.input.drop 0}
        rw [unchanged,next,List.drop_zero]
        exact RV.Same.refl _
      · cases stream : before.input with
        | nil => simp [RV.execAt,instruction,RV.exec,stream] at exec
        | cons word rest =>
          change RV.exec before (.inputRead r) = some after at exec
          simp only [RV.exec,stream] at exec
          obtain rfl := Option.some.inj exec
          have responseEq : response = word := by simp [response,stream]
          change RV.Same { (before.setReg r word).nextInstr with input := rest }
            {CellUpdate.update before (.register r) response with pc := target,input := rest}
          rw [responseEq,next]
          exact FieldSpecial.controls_same (FieldSpecial.register_update_same before r word) (before.pc + 4) rest }

end Airbender.UnifiedReduced.Standard.Construction.CSR

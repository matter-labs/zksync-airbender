module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Nop.RegisterBindings
public import Proven.Trace.Construction.CellRegisters
public import Proven.Trace.Construction.FieldRow
public import Proven.Trace.Construction.FieldProgram

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop
open Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def logicalWith (profile : Profile) (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) :
    Nat → ZMod profile.modulus := (parameters before time previous).frame.apply assignment

/-- x0 preprocessing constructs the common frame and actual public program
    entry in either host; all native evidence is supplied by the adapter. -/
noncomputable def buildFieldRow (profile : Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (instruction : RV.Instr)
    (consistent : CellUpdate.Consistent cells before image)
    (registers : ∀ r, Cell.register r ∈ cells) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (fields : UnifiedReduced.rvDecoderFields instruction = some rvNopFields)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    FieldRow.Certificate profile cells before after image time := by
  let regs := fun _ : Fin 3 => (0 : RV.Reg)
  let previous := RegisterSchedule.previous image time regs
  let w := logicalWith profile before time previous
  let target := BitVec.ofNat 32 (before.pc.toNat + 4)
  let entry : UnifiedReduced.RVProgramEntry := ⟨before.pc,RV.read before.rom before.pc 4,rvNopFields⟩
  have regConsistent := CellRow.register_consistent cells before image consistent registers
  have columns : ∀ i ∈ CellView.columns, w i = (CellTokens.view image time 0 (.register 0) (.register 0) 0).bank i := by
    intro i member
    exact (register_columns (p := profile.modulus) before image time regConsistent i member).trans
      (CellRow.register_columns image time regs 0 i member).symm
  have active : w 4 = 1 := by cases profile <;> rfl
  have holds := source_holds (parameters before time previous) pcFits aligned fits
    (RegisterSchedule.previous_earlier image time regs history) profile (ROM.wordsRV before)
  have finish : (Row.finish (⟨.machine,w⟩ : Row profile.modulus UnifiedFamily)) =
      PCState.boundary target (Clock.encode (time + 4)) := by
    change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
      Clock.encode (time + 4)⟩ : PCState.State profile.modulus) = _
    simp only [target,PCState.boundary,PCState.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pcFits,Arithmetic.limbBase]
  have query : UnifiedReduced.decoderQuery w = entry.query := by cases profile <;> kernel_rfl
  have agrees := FieldAgreement.ordinary profile cells before after image time 0 0 (.register 0) (.register 0) 0 w entry instruction
    consistent aligned (by omega) columns (by intro i; fin_cases i <;> exact registers 0) cellsAligned
    (FieldRow.core_of_satisfies profile before w holds) active query fields fetched rfl fetched stepped
  have targetWord : (Arithmetic.Word.mk (w 30).val (w 31).val).toBitVec = target := by
    have result := congrArg (fun state => state.word.toBitVec) finish
    rw [FieldRow.boundary_word] at result
    exact result
  rw [targetWord] at agrees
  exact {
    first := 0
    second := .register 0
    third := .register 0
    inside := by intro i; fin_cases i <;> exact registers 0
    value := 0
    target := target
    assignment := w
    zero := fun _ => rfl
    active := active
    columns := columns
    start := rfl
    finish := finish
    satisfies := holds
    entry := ⟨before.pc,RV.read before.rom before.pc 4,RVMachineDecoderData.ofOrdinary (family := fun _ => .unified) rvNopFields⟩
    family := rfl
    built := FieldProgram.entry_built profile before after instruction rvNopFields fields fetched stepped
    query := by cases profile <;> kernel_rfl
    read := false
    readFlag := by cases profile <;> rfl
    noRequest := by cases profile <;> rfl
    noSpecial5 := by
      intro bad
      exact FieldProgram.ordinary_no_special instruction _ fields (Option.some.inj (fetched.symm.trans bad))
    response := by intro impossible; cases impossible
    agreement := by simpa only [Bool.toNat_false,List.drop_zero,CellUpdate.input] using agrees }

end Airbender.UnifiedReduced.Standard.Construction.Nop

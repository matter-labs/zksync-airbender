module
public import Proven.Trace.Construction.FieldRow
public import Proven.Trace.Construction.FieldProgram

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Package an ordinary instruction's constructed assignment and frame. The
    common soundness theorem supplies actual architectural agreement. -/
noncomputable def ofOrdinary (profile : Standard.Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (first : RV.Reg) (second third : Cell)
    (value target : BitVec 32) (w : Nat → ZMod profile.modulus) (data : DecoderData UnifiedFamily)
    (instruction : RV.Instr)
    (consistent : CellUpdate.Consistent cells before image) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (inside : ∀ i : Fin 3, (![.register first,second,third] : Fin 3 → Cell) i ∈ cells)
    (zero : third = .register 0 → value = 0) (active : w 4 = 1)
    (columns : ∀ i ∈ CellView.columns, w i = (CellTokens.view image time first second third value).bank i)
    (start : (Row.start (⟨.machine,w⟩ : Row profile.modulus UnifiedFamily)) =
      PCState.boundary before.pc (Clock.encode time))
    (finish : (Row.finish (⟨.machine,w⟩ : Row profile.modulus UnifiedFamily)) =
      PCState.boundary target (Clock.encode (time + 4)))
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment w)
      (Modular.Construction.operations profile (ROM.wordsRV before) ++ UnifiedReduced.importedConstraintsTimestampLookups))
    (query : UnifiedReduced.decoderQuery w =
      (⟨before.pc,RV.read before.rom before.pc 4,data⟩ : UnifiedReduced.RVProgramEntry).query)
    (readFlag : w 19 = 0) (noRequest : w 18 = 0)
    (fields : UnifiedReduced.rvDecoderFields instruction = some data)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    Certificate profile cells before after image time := by
  have agrees := FieldAgreement.ordinary profile cells before after image time 0 first second third value w _ instruction
    consistent aligned fits columns inside cellsAligned (core_of_satisfies profile before w holds)
    active query fields fetched rfl fetched stepped
  have targetWord : (Arithmetic.Word.mk (w 30).val (w 31).val).toBitVec = target := by
    have result := congrArg (fun state => state.word.toBitVec) finish
    rw [boundary_word] at result
    exact result
  rw [targetWord] at agrees
  exact {
    first := first
    second := second
    third := third
    inside := inside
    value := value
    target := target
    assignment := w
    zero := zero
    active := active
    columns := columns
    start := start
    finish := finish
    satisfies := holds
    entry := ⟨before.pc,RV.read before.rom before.pc 4,RVMachineDecoderData.ofOrdinary (family := fun _ => .unified) data⟩
    family := rfl
    built := FieldProgram.entry_built profile before after instruction data fields fetched stepped
    query := (FieldProgram.shared_query w).trans
      (query.trans (FieldProgram.ordinary_query ⟨before.pc,RV.read before.rom before.pc 4,data⟩).symm)
    read := false
    readFlag := readFlag
    noRequest := noRequest
    noSpecial5 := by
      intro bad
      exact FieldProgram.ordinary_no_special instruction _ fields (Option.some.inj (fetched.symm.trans bad))
    response := by intro impossible; cases impossible
    agreement := by simpa only [Bool.toNat_false,List.drop_zero,CellUpdate.input] using agrees }

end Airbender.Trace.Construction.FieldRow

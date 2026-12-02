module
import all Mathlib.Data.List.Sort
public import Proven.Trace.Construction.UnifiedCompleteness
public import Mathlib.Algebra.MvPolynomial.Basic
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedBoundary.Witness
open Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Independent indeterminates retain every memory and lookup challenge. -/
noncomputable def challenges : NativeMemory.Challenges (MvPolynomial (Fin 8) (ZMod babyBearModulus)) where
  memory := {
    embed := MvPolynomial.C
    additive := MvPolynomial.X 0
    weights := fun i => MvPolynomial.X ⟨i.val+1,by omega⟩
    windows := id }
  lookupAlpha := MvPolynomial.X 7

def initial : RV.State where
  pc := 0
  regFile _ := 0
  rom address := if address = 0 then 0x33 else 0
  mem _ := 0
  input := [7]

def after : RV.State := (initial.setReg 0 0).nextInstr

theorem reset : Reset initial where
  pc := rfl
  registers reg := by simp [initial,RV.State.getReg]
  memory address := rfl

theorem stepped : RV.stepAt RV.ROM_END initial = some after := by kernel_rfl

theorem execution : Execution RV.ROM_END initial [after] after := .snoc .nil stepped

theorem supported : ∀ edge ∈ links initial [after], CellRow.Supported cells edge.1 := by
  intro edge member
  have same : edge = (initial,after) := List.mem_singleton.mp member
  subst edge
  refine ⟨.register (.arithmetic .add 0 0 0 0),?_,trivial⟩
  kernel_rfl

/-- A positive complete BabyBear native execution has all 64 initialized windows,
    all terminal tokens, an independent nonempty input and symbolic challenges. -/
theorem complete : ∃ native : UnifiedTrace babyBearModulus,
    Standard.NativeEvidence .babyBear native initial cells ∧ native.rows.length = 1 ∧
      native.terminal.word.toBitVec = after.pc ∧
      after.input = initial.input.drop (ExternalStream.count Machine.unifiedIsRead native.rows) ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ cells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec :=
  UnifiedBoundary.complete challenges reset execution supported (by decide)

end Airbender.Trace.Construction.UnifiedBoundary.Witness

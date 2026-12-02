module
public import Human.Helpers.UnifiedReduced.InstructionDomain
public import Proven.Trace.Construction.CellInstructions

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Translate the architectural domain to the internal constructor grammar. -/
theorem instruction_allowed (cells : List Cell) (before : RV.State) (i : RV.Instr)
    (allowed : InstructionDomain.Allowed cells before i) :
    ∃ spec : Instruction, spec.instruction = i ∧ spec.Covered cells before := by
  cases i with
  | lui rd imm => exact ⟨.register (.arithmetic .lui rd 0 0 imm), rfl, trivial⟩
  | auipc rd imm => exact ⟨.register (.arithmetic .auipc rd 0 0 imm), rfl, trivial⟩
  | jal rd imm => exact ⟨.register (.control .jal rd 0 0 imm), rfl, trivial⟩
  | jalr rd rs1 imm => exact ⟨.register (.control .jalr rd rs1 0 imm), rfl, trivial⟩
  | branch cond rs1 rs2 imm =>
    cases cond
    all_goals first
      | exact ⟨.register (.control .beq 0 rs1 rs2 imm), rfl, trivial⟩
      | exact ⟨.register (.control .bne 0 rs1 rs2 imm), rfl, trivial⟩
      | exact ⟨.register (.control .blt 0 rs1 rs2 imm), rfl, trivial⟩
      | exact ⟨.register (.control .bge 0 rs1 rs2 imm), rfl, trivial⟩
      | exact ⟨.register (.control .bltu 0 rs1 rs2 imm), rfl, trivial⟩
      | exact ⟨.register (.control .bgeu 0 rs1 rs2 imm), rfl, trivial⟩
  | rev8 rd rs1 => exact ⟨.register (.shift .rev8 rd rs1 0 0), rfl, trivial⟩
  | mop op rd rs1 rs2 =>
    cases op
    all_goals first
      | exact ⟨.register (.arithmetic .triAdd rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.modular .add rd rs1 rs2), rfl, trivial⟩
      | exact ⟨.register (.modular .sub rd rs1 rs2), rfl, trivial⟩
      | exact ⟨.register (.modular .mul rd rs1 rs2), rfl, trivial⟩
      | exact ⟨.register (.modular .fma rd rs1 rs2), rfl, trivial⟩
  | op op rd rs1 rs2 =>
    cases op
    all_goals first
      | exact ⟨.register (.arithmetic .add rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.arithmetic .sub rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.comparison .slt rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.comparison .sltu rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.shift .sll rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.shift .srl rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.shift .sra rd rs1 rs2 0), rfl, trivial⟩
      | exact ⟨.register (.binary .xor rd rs1 rs2), rfl, trivial⟩
      | exact ⟨.register (.binary .or rd rs1 rs2), rfl, trivial⟩
      | exact ⟨.register (.binary .and rd rs1 rs2), rfl, trivial⟩
      | exact allowed.elim
  | opImm op rd rs1 imm =>
    cases op with
    | add => exact ⟨.register (.arithmetic .addImmediate rd rs1 0 imm), rfl, trivial⟩
    | slt => exact ⟨.register (.comparison .slti rd rs1 0 imm), rfl, trivial⟩
    | sltu => exact ⟨.register (.comparison .sltiu rd rs1 0 imm), rfl, trivial⟩
    | xor => exact ⟨.register (.binaryImmediate .xor rd rs1 imm), rfl, trivial⟩
    | or => exact ⟨.register (.binaryImmediate .or rd rs1 imm), rfl, trivial⟩
    | and => exact ⟨.register (.binaryImmediate .and rd rs1 imm), rfl, trivial⟩
    | sll =>
      refine ⟨.register (.shift .slli rd rs1 0 ⟨imm.toNat, allowed⟩), ?_, trivial⟩
      simp [Instruction.instruction, RegisterRow.Instruction.instruction, Standard.Construction.Shift.Mode.instruction]
    | srl =>
      refine ⟨.register (.shift .srli rd rs1 0 ⟨imm.toNat, allowed⟩), ?_, trivial⟩
      simp [Instruction.instruction, RegisterRow.Instruction.instruction, Standard.Construction.Shift.Mode.instruction]
    | sra =>
      refine ⟨.register (.shift .srai rd rs1 0 ⟨imm.toNat, allowed⟩), ?_, trivial⟩
      simp [Instruction.instruction, RegisterRow.Instruction.instruction, Standard.Construction.Shift.Mode.instruction]
    | sub | mul | mulhu | divu | remu => exact allowed.elim
  | xorRot n rd rs1 =>
    rcases allowed with rfl | rfl | rfl | rfl
    · exact ⟨.register (.xorRotate 0 rd rs1), rfl, trivial⟩
    · exact ⟨.register (.xorRotate 1 rd rs1), rfl, trivial⟩
    · exact ⟨.register (.xorRotate 2 rd rs1), rfl, trivial⟩
    · exact ⟨.register (.xorRotate 3 rd rs1), rfl, trivial⟩
  | load bytes signed rd rs1 imm =>
    by_cases size : bytes = 4
    · subst bytes
      cases signed
      · exact allowed.elim
      · refine ⟨.memory false rd rs1 0 imm, rfl, ?_⟩
        rcases allowed with zero | covered
        · exact Or.inl ⟨rfl, zero⟩
        · exact Or.inr covered
    · simp [InstructionDomain.Allowed, size] at allowed
  | store bytes rs2 rs1 imm =>
    by_cases size : bytes = 4
    · subst bytes
      exact ⟨.memory true 0 rs1 rs2 imm, rfl, Or.inr allowed⟩
    · simp [InstructionDomain.Allowed, size] at allowed
  | inputRead r => exact ⟨.csr true r, rfl, allowed⟩
  | inputWrite r => exact ⟨.csr false r, rfl, allowed⟩
  | delegate _ => exact allowed.elim

end Airbender.Trace.Construction.CellRow

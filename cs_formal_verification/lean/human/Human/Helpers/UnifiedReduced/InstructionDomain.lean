module
public import Human.Helpers.Context.RVPooledBoundary
public import Human.Helpers.UnifiedReduced.MemoryMap

@[expose] public section
namespace Airbender.UnifiedReduced.InstructionDomain
open Trace
set_option autoImplicit false

/-- Architectural instruction and address coverage shared by both unified CPU
    layouts. These conditions mention no circuit assignment or acceptance proof. -/
def Allowed (cells : List Cell) (before : RV.State) : RV.Instr → Prop
  | .lui _ _ | .auipc _ _ | .jal _ _ | .jalr _ _ _ | .branch _ _ _ _
  | .rev8 _ _ | .mop _ _ _ _ => True
  | .op .mul _ _ _ | .op .mulhu _ _ _ | .op .divu _ _ _ | .op .remu _ _ _ => False
  | .op _ _ _ _ => True
  | .opImm .sll _ _ imm | .opImm .srl _ _ imm | .opImm .sra _ _ imm => imm.toNat < 32
  | .opImm .add _ _ _ | .opImm .slt _ _ _ | .opImm .sltu _ _ _
  | .opImm .xor _ _ _ | .opImm .or _ _ _ | .opImm .and _ _ _ => True
  | .xorRot n _ _ => n = 16 ∨ n = 12 ∨ n = 8 ∨ n = 7
  | .load 4 true rd rs1 imm => rd = 0 ∨ .ram (before.getReg rs1 + imm) ∈ cells
  | .store 4 _ rs1 imm => .ram (before.getReg rs1 + imm) ∈ cells
  | .inputRead r | .inputWrite r => r ≠ 0
  | _ => False

end Airbender.UnifiedReduced.InstructionDomain

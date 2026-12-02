module
public import Proven.Compiler.CPUCompleteness.MulDiv.Complete

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv.Witness
open Trace
set_option warningAsError true
set_option maxRecDepth 32768

/-- Full-width MULHU exercises all four native product columns and carries. -/
def before : RV.State where
  pc := 65532
  regFile r := if r = 1 ∨ r = 2 then 4294967295 else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x0220b1b3#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem _ := 0

def after : RV.State := (before.setReg 3 4294967294).nextInstr

theorem selected : Selected .mulDiv (.op .mulhu 3 1 2) :=
  ⟨_,decoder_fields .mulhu 3 1 2 (by decide),rfl⟩

theorem premises : Inputs (.op .mulhu 3 1 2) before after 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem satisfiable : MulDivCompletenessSatisfiableClaim :=
  ⟨before,after,selected,premises,rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    complete _ selected _ _ _ _ premises⟩

/-- A second architectural witness checks the zero-divisor branch of DIVU. -/
def zeroBefore : RV.State where
  pc := 65532
  regFile r := if r = 1 then 0x89abcdef else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x0220d1b3#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem _ := 0

def zeroAfter : RV.State := (zeroBefore.setReg 3 4294967295).nextInstr

theorem zero_selected : Selected .mulDiv (.op .divu 3 1 2) :=
  ⟨_,decoder_fields .divu 3 1 2 (by decide),rfl⟩

theorem zero_premises : Inputs (.op .divu 3 1 2) zeroBefore zeroAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem zero_realizes :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows zeroBefore [entry])),
      Realizes .mulDiv (.op .divu 3 1 2) zeroBefore zeroAfter 524284 (fun _ => 0) entry native :=
  complete _ zero_selected _ _ _ _ zero_premises

end Airbender.Compiler.CPUCompleteness.MulDiv.Witness

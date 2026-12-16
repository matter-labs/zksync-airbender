module
public import Proven.Compiler.CPUCompleteness.Shift.Complete

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift.Witness
open Trace
set_option warningAsError true
set_option maxRecDepth 32768

/-- XORI exercises both immediate bytes and their negative sign extension. -/
def before : RV.State where
  pc := 65532
  regFile r := if r = 1 then 0x12345678 else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0xfff0c193#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem _ := 0

def after : RV.State := (before.setReg 3 0xedcba987).nextInstr

theorem selected : Selected .shiftBinop (.opImm .xor 3 1 4294967295) :=
  ⟨_,immediate_fields .xor 3 1 4294967295 (by decide),rfl⟩

theorem premises : Inputs (.opImm .xor 3 1 4294967295) before after 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem satisfiable : ShiftBinopCompletenessSatisfiableClaim :=
  ⟨before,after,selected,premises,rfl,by kernel_rfl,by kernel_rfl,
    complete _ selected _ _ _ _ premises⟩

end Airbender.Compiler.CPUCompleteness.Shift.Witness

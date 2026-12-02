module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Complete

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory.Witness
open Trace
set_option warningAsError true
set_option maxRecDepth 32768

/-- SB changes the high byte of the upper half, preserving the other three. -/
def before : RV.State where
  pc := 65532
  regFile r := if r = 1 then 4194307 else if r = 2 then 0x89abcdef else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x00208023#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem address := if 4194304 ≤ address.toNat ∧ address.toNat < 4194308 then
    (0x10203040#32).extractLsb' (8*(address.toNat-4194304)) 8 else 0

def after : RV.State := (before.store 4194307 0x89abcdef 1).nextInstr

theorem selected : Selected .subwordMemory (.store 1 2 1 0) :=
  ⟨_,decoder_fields .sb 0 1 2 0 (by intro impossible; cases impossible),rfl⟩

theorem premises : Inputs (.store 1 2 1 0) before after 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem satisfiable : SubwordMemoryCompletenessSatisfiableClaim :=
  ⟨before,after,selected,premises,rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    complete _ selected _ _ _ _ premises⟩

end Airbender.Compiler.CPUCompleteness.SubwordMemory.Witness

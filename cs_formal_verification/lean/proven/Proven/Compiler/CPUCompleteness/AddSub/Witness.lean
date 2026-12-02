module
public import Proven.Compiler.CPUCompleteness.AddSub.Caller
public import Proven.Trace.Construction.RegisterCompletenessWitness
public import Proven.Trace.Construction.CellCSRWitness
public import Proven.UnifiedReduced.Caller.Construction.Witness

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub.Witness
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

abbrev arithmeticBefore := Construction.RegisterRow.Witness.before
abbrev arithmeticAfter := Construction.RegisterRow.Witness.middle

theorem arithmetic_inputs : Inputs (arithmeticInstruction .add 9 6 7 0) arithmeticBefore arithmeticAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem arithmetic : AddSubArithmeticCompletenessSatisfiableClaim :=
  ⟨arithmeticBefore,arithmeticAfter,arithmetic_inputs,rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    arithmetic_complete .add 9 6 7 0 _ _ _ _ arithmetic_inputs⟩

/-- Nonzero Montgomery multiplication, with the full result checked in the claim. -/
def modularBefore : RV.State where
  pc := 65532
  regFile r := if r = 1 ∨ r = 2 then 1 else 0
  mem _ := 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x8a20c1f3#32).extractLsb' (8*(address.toNat-65532)) 8 else 0

def modularAfter : RV.State := (modularBefore.setReg 3 943718400).nextInstr

theorem modular_inputs : Inputs (.mop .mul 3 1 2) modularBefore modularAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem modular : AddSubModularCompletenessSatisfiableClaim :=
  ⟨modularBefore,modularAfter,modular_inputs,rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    modular_complete .mul 3 1 2 _ _ _ _ modular_inputs⟩

abbrev inputBefore := Construction.CellRow.CSRWitness.before
abbrev inputAfter := Construction.CellRow.CSRWitness.first

theorem input_inputs : Inputs (.inputRead 9) inputBefore inputAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem input : AddSubInputCompletenessSatisfiableClaim :=
  ⟨inputBefore,inputAfter,by decide,input_inputs,rfl,rfl,rfl,by kernel_rfl,
    input_complete 9 (by decide) _ _ _ _ input_inputs⟩

def discardBefore : RV.State where
  pc := 65532
  regFile _ := 7
  mem _ := 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x02208033#32).extractLsb' (8*(address.toNat-65532)) 8 else 0

def discardAfter : RV.State := (discardBefore.setReg 0 49).nextInstr

theorem discard_fields : rvMachineDecoderFields .unrolledFullUnsigned (.op .mul 0 1 2) = some nopData := by kernel_rfl

theorem discard_inputs : Inputs (.op .mul 0 1 2) discardBefore discardAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem discard : AddSubDiscardCompletenessSatisfiableClaim :=
  ⟨.op .mul 0 1 2,discardBefore,discardAfter,discard_fields,discard_inputs,rfl,rfl,
    discard_complete _ discard_fields _ _ _ _ discard_inputs⟩

abbrev callerBefore := Caller.Construction.Witness.before
abbrev callerAfter := Caller.Construction.Witness.after

theorem caller_inputs : Inputs (.delegate .bigint) callerBefore callerAfter 524284 (fun _ => 0) := by
  exact ⟨by decide,by decide,fun _ => by decide,Caller.Construction.Witness.fetched,Caller.Construction.Witness.stepped⟩

theorem caller : AddSubCallerCompletenessSatisfiableClaim :=
  ⟨callerBefore,callerAfter,by decide,caller_inputs,rfl,
    caller_complete .bigint (by decide) _ _ _ _ caller_inputs⟩

end Airbender.Compiler.CPUCompleteness.AddSub.Witness

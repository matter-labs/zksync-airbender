module
public import Proven.Compiler.CPUCompleteness.Shift.Frame
public import Proven.Compiler.CPUCompleteness.Shift.Lookups

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def nativeData (data : DecoderData UnifiedFamily) (tag mask : Nat) : RVMachineDecoderData :=
  ⟨.pooled .shiftBinop,data.rs1.toNat,data.rs2.toNat,data.rd.toNat,data.immediate,mask,tag⟩

end Airbender.Compiler.CPUCompleteness.Shift

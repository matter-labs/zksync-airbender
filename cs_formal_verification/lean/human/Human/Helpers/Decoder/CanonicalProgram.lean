module
public import Human.Helpers.Decoder.RVMachineProgram

@[expose] public section
namespace Airbender.CanonicalProgram
open Trace

/-- Public .text occupies a word-aligned ROM prefix; every supplied word has its
    fixed decoder slot, including unsupported words. The remaining slots are sentinels. -/
def addresses (textWords : Nat) : List (BitVec 32) :=
  (List.range textWords).map fun i => BitVec.ofNat 32 (4*i)

def program (initial : RV.State) (textWords : Nat) : List RVMachineProgramEntry :=
  (addresses textWords).filterMap (rvMachineProgramEntryWith .unified initial)

end Airbender.CanonicalProgram

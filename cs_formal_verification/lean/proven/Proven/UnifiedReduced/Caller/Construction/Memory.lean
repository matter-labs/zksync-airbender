module
public import Proven.UnifiedReduced.Caller.Construction.Row
public import Proven.Trace.Construction.CellPorts
public import Proven.Trace.Construction.RegisterTokens
public import Human.Helpers.UnifiedReduced.MixedMemory

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Trace Trace.Construction Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The virtual CSR tuple is accounted for by request matching. The two
    architectural ports refresh x0 at ticks zero and two. -/
def writes (time : Nat) : List TimedMemory.Write :=
  [⟨.register 0,time,0⟩,⟨.register 0,time+2,0⟩]

def architecturalSteps (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind) :
    List (MemoryToken babyBearModulus × MemoryToken babyBearModulus) :=
  Caller.architecturalPorts.toList.map fun port =>
    (readToken (logical before image time kind) port,
      writeToken UnifiedReduced.importedConstraintsTraceColumns (logical before image time kind) port)

/-- The native architectural caller ports are exactly its executed refreshes. -/
theorem memory_steps (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind)
    (zero : (image (.register 0)).2 = 0) (aligned : time%4 = 0) :
    architecturalSteps before image time kind =
      Construction.edges (TimedMemory.nativeImage image) ((writes time).map TimedMemory.Write.native) := by
  have selected := congrArg (fun steps : List (MemoryToken babyBearModulus × MemoryToken babyBearModulus) =>
    steps.take 1 ++ steps.drop 2) (CellPorts.imported_steps (logical before image time kind))
  change architecturalSteps before image time kind =
    (CellPorts.steps (logical before image time kind)).take 1 ++
      (CellPorts.steps (logical before image time kind)).drop 2 at selected
  rw [selected]
  have cellZero : (image (.register (0#5))).2 = 0#32 := zero
  have two := Clock.access_no_carry time 2 aligned (by decide)
  simp [CellPorts.steps,CellPorts.address,CellPorts.wordCode,RegisterPorts.wordCode,RegisterPorts.address,
    logical,frame,parameters,previous,assignment,Frame.apply,Parameters.frame,
    Construction.edges,Construction.Write.edge,Construction.Write.apply,Construction.token,
    TimedMemory.nativeImage,TimedMemory.Write.native,writes,Cell.addressCode,Clock.encode,cellZero,Arithmetic.Word.ofBitVec,
    two.1,two.2,Nat.cast_add]

end Airbender.UnifiedReduced.Caller.Construction

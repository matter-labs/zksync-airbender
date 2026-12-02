module
public import Human.Trace.UnifiedReduced.Proth120Padding
public import Human.Circuits.UnifiedReduced.Proth120Windows
public import Human.Helpers.Context.RVPooledBoundary

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120
open Trace
set_option autoImplicit false

/-- The inline sets use the assignments of the actual physical trace rows. -/
noncomputable def inlineWitness (trace : WrapTrace) (tops : Vector Nat 2) :
    InitsTeardowns.Witness proth120Modulus importedLayout :=
  ⟨tops,fun position => ((trace.rows[position]?).map (fun row => row.assignment)).getD (fun _ => 0)⟩

/-- After the 32 public register tokens, the RAM boundary is exactly the two
    imported inline initialization and teardown windows. -/
def InlineBoundary (trace : WrapTrace) (tops : Vector Nat 2) : Prop :=
  trace.initialMemory.drop 32 = (inlineWitness trace tops).initTokens ∧
    trace.terminalMemory.drop 32 = (inlineWitness trace tops).teardownTokens

/-- The native padded trace and its actual inline windows realize execution and
    force every tracked starting RAM word to zero. Registers are public state. -/
def InlineTraceSoundnessClaim : Prop :=
  ∀ (trace : WrapTrace) (initial : RV.State) (cells : List Cell) (tops : Vector Nat 2),
    PaddedInputs trace initial cells → tops[0] < tops[1] → tops[1] < 256 →
    cells = registerCells ++ InitsTeardowns.windowCells importedLayout tops.toList →
    InlineBoundary trace tops → trace.rows.length = 2 ^ importedLayout.traceLog →
    TraceResult (PaddingBoundary.active trace) initial cells ∧
      ∀ address, Cell.ram address ∈ cells → RV.read initial.mem address 4 = 0

def InlineTraceSoundnessSatisfiableClaim : Prop :=
  ∃ trace initial cells, ∃ tops : Vector Nat 2,
    PaddedInputs trace initial cells ∧ tops[0] < tops[1] ∧ tops[1] < 256 ∧
    cells = registerCells ++ InitsTeardowns.windowCells importedLayout tops.toList ∧
    InlineBoundary trace tops ∧ trace.rows.length = 2 ^ importedLayout.traceLog ∧
    (PaddingBoundary.active trace).rows.length = 1 ∧ initial.input ≠ [] ∧
    ∃ r, RV.decode (RV.read initial.rom initial.pc 4) = some (.inputRead r)

end Airbender.UnifiedReduced.Proth120

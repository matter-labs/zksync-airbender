import Machine.SailAgreement.Theorems

/-! # `runSail` and lean-sail's sequential interpreter

The Airbender machine runs the generated model with `runSail` (`Machine.lean`). lean-sail's own interpreter
`interpretSailEffects` keeps registers and memory in hash maps, which the kernel cannot evaluate
(`tools/sail/README.md`). The claims below carry every successful `runSail` run, and every finite machine run, to
lean-sail's interpreter.

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

open Sail Sail.ArchSem SailRV32 Machine

namespace Airbender

/-- lean-sail's sequential state for the generated RV32 registers. -/
abbrev SequentialSailState := SequentialState RegisterType

/-- The bytes that a memory request can reach: a 34-bit address and at most `maxRequestBytes` bytes. -/
def requestReach : Nat := 2 ^ 34 + maxRequestBytes

/-- The lean-sail state holds every register and every byte that a memory request can reach, with the values of the
`SailState`. The cycle counters are equal. -/
structure SequentialAgrees (state : SailState) (sequential : SequentialSailState) : Prop where
  /-- Each register has its `SailState` value. -/
  regs : ∀ register, sequential.regs.get? register = some (state.regs register)
  /-- Each byte that a memory request can reach has its `SailState` value. -/
  mem : ∀ address, address < requestReach → sequential.mem.get? address = some (state.mem address)
  /-- The cycle counters are equal. -/
  cycles : sequential.cycleCount = state.cycles

/-- The `SailState` that a lean-sail state describes. A register or byte that is not in its maps has its reset value
(ROM geometry `g`) or zero. -/
noncomputable def SequentialSailState.view (g : RV.RomGeometry) (sequential : SequentialSailState) : SailState where
  regs register := (sequential.regs.get? register).getD ((resetState g).regs register)
  mem address := (sequential.mem.get? address).getD 0
  cycles := sequential.cycleCount

/-- The lean-sail state with the register and byte values of `state` at every key that it holds. -/
noncomputable def SequentialSailState.update (sequential : SequentialSailState) (state : SailState) :
    SequentialSailState :=
  { sequential with
    regs := sequential.regs.map fun register _ => state.regs register
    mem := sequential.mem.map fun address _ => state.mem address
    cycleCount := state.cycles }

/-- The Airbender machine on lean-sail's sequential state. -/
structure SequentialMachine where
  /-- lean-sail's registers, memory and cycle counter. -/
  sail : SequentialSailState
  /-- The shadow RAM (`Machine.shadow`). -/
  shadow : Shadow
  /-- The input words not read yet. -/
  input : List (BitVec 32)

/-- One step of the machine with ROM geometry `g` (`step`) with lean-sail's interpreter. A Sail instruction runs under
`interpretSailEffects`; a delegation call is Airbender's own operation (`delegation`) on the state that the lean-sail
state describes. -/
noncomputable def SequentialMachine.step (g : RV.RomGeometry) (machine : SequentialMachine) : Option SequentialMachine :=
  match delegation g (machine.sail.view g) machine.shadow with
  | some result => result.map fun (state, shadow) => ⟨machine.sail.update state, shadow, machine.input⟩
  | none =>
    match (interpretSailEffects (sailStep (machine.input.headD 0))).run machine.sail, machine.input with
    | .ok (some false) sequential, input => some ⟨sequential, machine.shadow, input⟩
    | .ok (some true) sequential, _ :: rest => some ⟨sequential, machine.shadow, rest⟩
    | _, _ => none

/-- `n` machine steps with lean-sail's interpreter. -/
noncomputable def SequentialMachine.run (g : RV.RomGeometry) : Nat → SequentialMachine → Option SequentialMachine
  | 0, machine => some machine
  | n + 1, machine => (machine.step g).bind (SequentialMachine.run g n)

/-- Every successful `runSail` run of a Sail program is a successful run under lean-sail's `interpretSailEffects`
from every agreeing lean-sail state: the same value, and the final states agree. -/
def RunSailSimulationClaim : Prop :=
  ∀ {α : Type} (program : SailM α) (state state' : SailState) (sequential : SequentialSailState) (value : α),
    SequentialAgrees state sequential → runSail program state = .ok value state' →
    ∃ sequential', (interpretSailEffects program).run sequential = .ok value sequential' ∧
      SequentialAgrees state' sequential'

/-- Every finite run of the Airbender machine is a run of the same length with lean-sail's interpreter, from every
agreeing lean-sail state: the final states agree, the shadow RAM and the input are the same. -/
def MachineRunIsSequentialClaim : Prop :=
  ∀ (g : RV.RomGeometry) (n : Nat) (machine machine' : Machine) (sequential : SequentialSailState),
    SequentialAgrees machine.sail sequential → run g n machine = some machine' →
    ∃ sequential', SequentialMachine.run g n ⟨sequential, machine.shadow, machine.input⟩ =
        some ⟨sequential', machine'.shadow, machine'.input⟩ ∧ SequentialAgrees machine'.sail sequential'

end Airbender

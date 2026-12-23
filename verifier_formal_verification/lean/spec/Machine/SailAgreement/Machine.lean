/-
# Running the official Sail RISC-V model (RV32) on a simple state.

`SailRV32` is generated from sail-riscv by step 1 of `audit-verify.sh` (pins: `tools/sail/PINS.md`).
Sail's semantics is a program in an effect monad (`SailM`); `runSail` interprets those effects on
`SailState` the same way lean-sail's `interpretSailEffects` does on its hash-map state (`RunSailSimulationClaim`,
`Interpreter.lean`).
-/
import SailRV32

open Sail Sail.ArchSem SailRV32 SailRV32.Functions

namespace Machine

/-- All Sail registers (x1..x31, PC, CSRs, ...) and byte-addressed physical memory. -/
structure SailState where
  regs : (r : Register) → RegisterType r
  mem  : Nat → BitVec 8
  /-- The cycle counter: `clockCycle` increments it and `getCycleCount` reads it. -/
  cycles : Nat

/-- Set register `r` to `value`. -/
def SailState.set (σ : SailState) (r : Register) (value : RegisterType r) : SailState :=
  { σ with regs := fun r' => if h : r = r' then h ▸ value else σ.regs r' }

abbrev SailStateM := EStateM (Sail.Error exception) SailState

/-- The `numBytes` bytes at `addr`, little-endian. -/
def readBytes (mem : Nat → BitVec 8) (addr : Nat) : (numBytes : Nat) → BitVec (8 * numBytes)
  | 0 => 0#0
  | n+1 => (by omega : 8 * n + 8 = 8 * (n + 1)) ▸ ((readBytes mem (addr+1) n).append (mem addr))

/-- Memory after writing the `numBytes` bytes of `value` at `addr`, little-endian. -/
def writeBytes (mem : Nat → BitVec 8) (addr : Nat) : (numBytes : Nat) → BitVec (8 * numBytes) → (Nat → BitVec 8)
  | 0, _ => mem
  | n+1, value =>
    let bytes : BitVec (8 + 8 * n) := (by omega : 8 * (n + 1) = 8 + 8 * n) ▸ value
    let restWritten := writeBytes mem (addr+1) n (bytes.extractLsb' 8 (8*n))
    fun a => if a = addr then bytes.extractLsb' 0 8 else restWritten a

/-- The largest memory request in bytes. A request reaches only bytes below `2 ^ 34 + maxRequestBytes`. -/
def maxRequestBytes : Nat := 2 ^ 34

/-- The checks on a memory request. It has no tags, as lean-sail's `interpretSailEffects` requires. It has at most
`maxRequestBytes` bytes, so it reaches only bytes that an agreeing lean-sail state holds. -/
def checkRequest (req : MemRequest) : SailStateM Unit := do
  if req.numTag != 0 then throw (.Assertion "Tagged memory not supported")
  if maxRequestBytes < req.size then throw (.OutOfMemoryRange req.address.toNat)

/-- How each Sail effect acts on the state, as lean-sail's `interpretSailEffects` does on its hash-map state. Effects
with no meaning for a single in-order hart (barriers, cache/TLB ops, trace messages, ...) do nothing. -/
noncomputable def applyEffect : (eff : InstructionEffect) → SailStateM eff.ret
  | .regRead reg _ => do pure ((← get).regs reg)
  | .regWrite reg _ v => modify (·.set reg v)
  | .barrier _ | .cacheOp _ | .tlbOp _ | .translationStart _ | .translationEnd _ | .archException _
  | .returnException | .memWriteAnnounce _ | .printMessage _ => pure ()
  | .clockCycle => modify fun s => { s with cycles := s.cycles + 1 }
  | .getCycleCount => do pure (← get).cycles
  | .memRead req => do
      checkRequest req
      pure (.ok (readBytes (← get).mem req.address.toNat req.size, 0#req.numTag))
  | .memWrite req v _ => do
      checkRequest req
      modify fun s => { s with mem := writeBytes s.mem req.address.toNat req.size v }
      pure (.ok ())

/-- Run a Sail computation. Nondeterministic choices are resolved to the first option. -/
noncomputable def runSail {α} (m : SailM α) (σ : SailState) : EStateM.Result (Sail.Error exception) SailState α :=
  (FreeM.liftM (fun
    | .inl (.error err) => throw err
    | .inl (.ok eff) => applyEffect eff
    | .inr (n : Nat) => if h : 0 < n then pure (⟨0, h⟩ : Fin n) else throw .Unreachable) m : SailStateM α).run σ

end Machine

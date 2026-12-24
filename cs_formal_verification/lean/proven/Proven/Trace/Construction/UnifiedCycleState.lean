module
public import Proven.Trace.Construction.UnifiedCycle

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedCycle
open Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

variable {cells : List Cell} {before after : RV.State} {image : TimedMemory.Image} {time : Nat}

theorem Certificate.active (cert : Certificate cells before after image time) : cert.row.assignment 4 = 1 := by
  cases cert with
  | ordinary cert => exact cert.active
  | call => rfl

theorem Certificate.start (cert : Certificate cells before after image time) :
    cert.row.start = PCState.boundary before.pc (Clock.encode time) := by
  cases cert with
  | ordinary cert => exact cert.start
  | call cert => exact Caller.Construction.start before image time cert.kind

theorem Certificate.finish (cert : Certificate cells before after image time) :
    cert.row.finish = PCState.boundary after.pc (Clock.encode (time+4)) := by
  cases cert with
  | ordinary cert => exact cert.finish_after
  | call cert fetched history pcFits aligned fits zero =>
    change (CallerCycle.row cert).finish = _
    unfold CallerCycle.row
    rw [Caller.Construction.finish before image time cert.kind pcFits,cert.pc]
    congr 1

theorem Certificate.rom (cert : Certificate cells before after image time) : after.rom = before.rom := by
  cases cert with
  | ordinary cert => exact cert.rom
  | call cert => exact cert.rom

theorem Certificate.consistent_next (cert : Certificate cells before after image time)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (registerZero : Cell.register 0 ∈ cells) : CellUpdate.Consistent cells after cert.nextImage := by
  cases cert with
  | ordinary cert => exact cert.consistent_next consistent aligned
  | call cert => exact CallerCycle.consistent_next cert consistent aligned registerZero

theorem Certificate.before_next (cert : Certificate cells before after image time)
    (history : TimedMemory.Before image time) : TimedMemory.Before cert.nextImage (time+4) := by
  cases cert with
  | ordinary cert => exact cert.before_next history
  | call cert => exact CallerCycle.before_next cert history

theorem Certificate.clock (cert : Certificate cells before after image time) (fits : time < 524288*524288) :
    cert.row.clock = time := by
  change (timeOfPair cert.row.start.timestamp).value = time
  rw [cert.start]
  change (timeOfPair (Clock.encode (p := babyBearModulus) time)).value = time
  rw [Clock.decode_encode time fits]
  exact Nat.mod_add_div time 524288

theorem Certificate.isRead (cert : Certificate cells before after image time) : Machine.unifiedIsRead cert.row = cert.read := by
  cases cert with
  | ordinary cert => exact cert.isRead
  | call => change ((0 : ZMod babyBearModulus) == 1) = false; decide

theorem Certificate.input (cert : Certificate cells before after image time) :
    after.input = before.input.drop cert.read.toNat := by
  cases cert with
  | ordinary cert => exact cert.input
  | call cert => exact cert.input

theorem Certificate.response (cert : Certificate cells before after image time) :
    cert.read = true → before.input.head? = some (Machine.unifiedResponse cert.row) := by
  cases cert with
  | ordinary cert =>
    change cert.read = true → before.input.head? = some (Machine.unifiedResponse cert.row)
    rw [cert.response_word]
    exact cert.response
  | call => intro impossible; cases impossible

theorem Certificate.noSpecial5 (cert : Certificate cells before after image time) :
    RV.decode (RV.read before.rom before.pc 4) ≠ some (.delegate .keccak) := by
  cases cert with
  | ordinary cert => exact cert.noSpecial5
  | call cert fetched =>
    rw [fetched]
    intro equal
    exact cert.noKeccak (RV.Instr.delegate.inj (Option.some.inj equal))

end Airbender.Trace.Construction.UnifiedCycle

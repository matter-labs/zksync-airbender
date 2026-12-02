module
public import Proven.Trace.Construction.CallerCycle
public import Proven.Trace.Construction.FieldPathStream
public import Proven.Trace.Construction.FieldRowNative

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedCycle
open Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- One constructed unified CPU cycle, with its actual participating worker
    when the fetched instruction delegates. This is internal constructor data. -/
inductive Certificate (cells : List Cell) (before after : RV.State) (image : TimedMemory.Image) (time : Nat) where
  | ordinary (cert : FieldRow.Certificate .babyBear cells before after image time)
  | call (cert : WorkerInvocation.Certificate cells before after image time)
      (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate cert.kind))
      (history : TimedMemory.Before image time) (pcFits : before.pc.toNat+4 < 4294967296)
      (aligned : time%4 = 0) (fits : time+4 < 524288*524288)
      (zero : (image (.register 0)).2 = 0)

variable {cells : List Cell} {before after : RV.State} {image : TimedMemory.Image} {time : Nat}

def Certificate.row : Certificate cells before after image time → Row babyBearModulus UnifiedFamily
  | .ordinary cert => cert.row
  | .call cert .. => CallerCycle.row cert

def Certificate.workers : Certificate cells before after image time → List WorkerCertificate
  | .ordinary _ => []
  | .call cert .. => [cert.native]

def Certificate.workerRows : Certificate cells before after image time → List (Delegation.Row babyBearModulus)
  | .ordinary _ => []
  | .call cert .. => [cert.row]

def Certificate.writes : Certificate cells before after image time → List TimedMemory.Write
  | .ordinary cert => cert.writes
  | .call cert .. => CallerCycle.writes cert

def Certificate.nextImage (cert : Certificate cells before after image time) : TimedMemory.Image :=
  TimedMemory.finish image cert.writes

def Certificate.read : Certificate cells before after image time → Bool
  | .ordinary cert => cert.read
  | .call .. => false

def cpuSteps (row : Row babyBearModulus UnifiedFamily) : List (MemoryToken babyBearModulus × MemoryToken babyBearModulus) :=
  (Caller.machinePorts row).toList.map fun port => (readToken row.assignment port,writeToken row.columns row.assignment port)

def calls (row : Row babyBearModulus UnifiedFamily) : List (Delegation.Requests.Request babyBearModulus) :=
  if Caller.Selected row.assignment then [Caller.request row.assignment] else []

noncomputable def Certificate.native (cert : Certificate cells before after image time) (initial : RV.State)
    (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (rom : before.rom = initial.rom)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (address : before.pc ∈ addresses) (stepped : RV.stepAt RV.ROM_END before = some after) :
    UnifiedLogicalRowCertificate (NativePublicSetup.rows initial program) := by
  cases cert with
  | ordinary cert => exact cert.native initial addresses program rom publicImage address
  | call cert fetched history pcFits aligned fits zero =>
    exact Caller.Construction.native before after initial image time cert.kind addresses program cert.admitted
      fetched stepped history pcFits aligned fits rom publicImage address

theorem Certificate.native_row (cert : Certificate cells before after image time) (initial : RV.State)
    (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (rom : before.rom = initial.rom)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (address : before.pc ∈ addresses) (stepped : RV.stepAt RV.ROM_END before = some after) :
    (cert.native initial addresses program rom publicImage address stepped).row = cert.row := by
  cases cert <;> rfl

end Airbender.Trace.Construction.UnifiedCycle

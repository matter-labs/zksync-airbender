module
public import Proven.Trace.Construction.WorkerSemantics
public import Proven.Trace.Construction.FieldAgreement
public import Human.Compiler.WorkerCertificates

@[expose] public section
namespace Airbender.Trace.Construction.WorkerInvocation
open Arithmetic Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem calls_single (kind : RV.DelegationKind) (before : RV.State) :
    RV.calls [kind] (before.setPC before.pc) = RV.exec before (.delegate kind) := by
  have same : before.setPC before.pc = before := by cases before; rfl
  rw [same]
  simp only [RV.calls,RV.exec]
  generalize (RV.Delegation.effect kind (before.getReg 10) (before.getReg 11)
    (before.getReg 12) before.delegationRAM).bind before.applyEffect = result
  cases result <;> rfl

theorem agreement_of_exec (kind : RV.DelegationKind) (before after computed : RV.State)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate kind))
    (stepped : RV.stepAt RV.ROM_END before = some after)
    (localStep : ∃ next, RV.exec before (.delegate kind) = some next ∧ RV.Same next computed) :
    RV.Same after computed := by
  obtain ⟨next,step,same⟩ := localStep
  have actual : RV.exec before (.delegate kind) = some after :=
    (FieldAgreement.execution .babyBear before after (.delegate kind) fetched stepped).2.2
  rw [actual] at step
  obtain rfl := Option.some.inj step
  exact same

theorem agreement_of_calls (kind : RV.DelegationKind) (before after computed : RV.State)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate kind))
    (stepped : RV.stepAt RV.ROM_END before = some after)
    (localStep : ∃ next, RV.calls [kind] (before.setPC before.pc) = some next ∧ RV.Same next computed) :
    RV.Same after computed := by
  apply agreement_of_exec kind before after computed fetched stepped
  simpa only [calls_single] using localStep

/-- Internal data produced by an architectural worker constructor. Native
    acceptance and port bindings are conclusions of its factories. -/
structure Certificate (cells : List Cell) (before after : RV.State) (image : TimedMemory.Image) (time : Nat) where
  kind : RV.DelegationKind
  admitted : RVMachineConfig.unified.admitsDelegation kind = true
  noKeccak : kind ≠ .keccak
  native : WorkerCertificate
  row : Delegation.Row babyBearModulus
  standard : native.standardRow = some row
  footprint : WorkerSchedule.ReadFootprint row image
  covered : ∀ i, footprint.locations i ∈ cells
  bounded : ∀ i : Fin row.ports.size, (row.writeToken row.ports[i]).word.Bounded
  clock : ∀ i : Fin row.ports.size, (row.writeToken row.ports[i]).time = Clock.encode (time+3)
  fulfillment : Delegation.Requests.fulfillment row = ⟨kind.csr.toNat,Clock.encode (time+1)⟩
  agreement : RV.Same after ((ScheduledWrites.execute before (footprint.writes (time+3))).setPC (before.pc+4))

variable {cells : List Cell} {before after : RV.State} {image : TimedMemory.Image} {time : Nat}

def Certificate.writes (cert : Certificate cells before after image time) : List TimedMemory.Write :=
  cert.footprint.writes (time+3)

def Certificate.nextImage (cert : Certificate cells before after image time) : TimedMemory.Image :=
  TimedMemory.finish image cert.writes

theorem Certificate.pc (cert : Certificate cells before after image time) : after.pc = before.pc+4 := cert.agreement.1

theorem Certificate.rom (cert : Certificate cells before after image time) : after.rom = before.rom :=
  cert.agreement.2.2.1.trans (ScheduledWrites.rom before cert.writes)

theorem Certificate.input (cert : Certificate cells before after image time) : after.input = before.input :=
  cert.agreement.2.2.2.2.trans (ScheduledWrites.input before cert.writes)

theorem Certificate.consistent_next (cert : Certificate cells before after image time)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned) :
    CellUpdate.Consistent cells after cert.nextImage := by
  intro cell member
  rw [Proofs.readRV_congr_same cert.agreement,CellUpdate.read_pc]
  exact (cert.footprint.history (time+3) cells before consistent aligned cert.covered).2 cell member

theorem finish_before (image : TimedMemory.Image) (writes : List TimedMemory.Write) (boundary : Nat)
    (initial : TimedMemory.Before image boundary) (fits : ∀ write ∈ writes, write.time < boundary) :
    TimedMemory.Before (TimedMemory.finish image writes) boundary := by
  induction writes generalizing image with
  | nil => exact initial
  | cons write rest ih =>
    apply ih (write.apply image) _ (fun other member => fits other (List.mem_cons_of_mem _ member))
    intro cell
    unfold TimedMemory.Write.apply
    split
    · exact fits write List.mem_cons_self
    · exact initial cell

theorem Certificate.before_next (cert : Certificate cells before after image time)
    (previous : TimedMemory.Before image time) : TimedMemory.Before cert.nextImage (time+4) := by
  apply finish_before image cert.writes (time+4)
  · intro cell; have older := previous cell; omega
  · intro write member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    change time+3 < time+4
    omega

theorem Certificate.memory_steps (cert : Certificate cells before after image time) :
    cert.row.memorySteps = Construction.edges (TimedMemory.nativeImage image) (cert.writes.map TimedMemory.Write.native) :=
  cert.footprint.memory_steps (time+3) cert.clock cert.bounded

end Airbender.Trace.Construction.WorkerInvocation

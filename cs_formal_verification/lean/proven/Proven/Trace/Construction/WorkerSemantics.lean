module
public import Proven.Trace.Construction.WorkerObservations
public import Proven.Bigint.RVCallStep
public import Proven.Bigint.Memory
public import Proven.Blake2G.RVNativeCall
public import Proven.Blake2Round.Mask.RVNativeCall

@[expose] public section
namespace Airbender.Trace.Construction.WorkerSchedule
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

variable {image : TimedMemory.Image} {w : Nat → ZMod babyBearModulus}
variable {cells : List Cell} {before : RV.State} {time : Nat}

/-- The constructed bigint history executes the actual guest delegation. This
    internal bridge uses the existing native soundness theorem. -/
theorem bigint_exec (foot : ReadFootprint ⟨.bigint,w⟩ image)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment w) (Bigint.clockConstraints Bigint.setupTable))
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, foot.locations i ∈ cells) (fits : time < 524288*524288)
    (clock : ∀ i : Fin (⟨.bigint,w⟩ : Delegation.Row babyBearModulus).ports.size, ((⟨.bigint,w⟩ : Delegation.Row babyBearModulus).writeToken
      (⟨.bigint,w⟩ : Delegation.Row babyBearModulus).ports[i]).time = Clock.encode time) :
    ∃ next, RV.exec before (.delegate .bigint) = some next ∧
      RV.Same next ((ScheduledWrites.execute before (foot.writes time)).setPC (before.pc+4)) := by
  have bounds := Bigint.Proofs.memory_write_rule (by decide) holds foot.all_reads_bounded
  have history := foot.native_history time cells before consistent aligned covered fits clock
    (fun i => bounds _ (Array.getElem_mem i.isLt))
  apply Bigint.Proofs.rv_bigint_call_local
    (Verification.holds_of_sublist holds (List.sublist_append_left _ _))
    (foot.all_ports time cells before consistent aligned covered) foot.address_unique aligned history
  exact List.reverse_perm _

theorem blake_g_exec (foot : ReadFootprint ⟨.blakeG,w⟩ image)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment w)
      (Blake2G.clockConstraints (Blake2G.setupTable Blake2G.Control.controllerRows)))
    (active : w 0 = 1)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, foot.locations i ∈ cells) (fits : time < 524288*524288)
    (clock : ∀ i : Fin (⟨.blakeG,w⟩ : Delegation.Row babyBearModulus).ports.size, ((⟨.blakeG,w⟩ : Delegation.Row babyBearModulus).writeToken
      (⟨.blakeG,w⟩ : Delegation.Row babyBearModulus).ports[i]).time = Clock.encode time) :
    ∃ next, RV.calls [.blakeG] (before.setPC before.pc) = some next ∧
      RV.Same next ((ScheduledWrites.execute before (foot.writes time)).setPC (before.pc+4)) := by
  have bounds := Blake2G.Proofs.memory_write_rule (by decide) (by decide) holds foot.all_reads_bounded
  have history := foot.native_history time cells before consistent aligned covered fits clock
    (fun i => bounds _ (Array.getElem_mem i.isLt))
  apply Blake2G.Proofs.rv_native_g_call holds active foot.all_reads_bounded
    (fun port member => by
      obtain ⟨cell,_,observed⟩ := foot.all_ports time cells before consistent aligned covered port member
      exact ⟨cell,observed⟩) history (List.reverse_perm _) aligned before.pc

theorem blake_round_exec (foot : ReadFootprint ⟨.blakeRound,w⟩ image)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment w)
      (Blake2Round.clockConstraints Blake2Round.setupTable))
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, foot.locations i ∈ cells) (fits : time < 524288*524288)
    (clock : ∀ i : Fin (⟨.blakeRound,w⟩ : Delegation.Row babyBearModulus).ports.size, ((⟨.blakeRound,w⟩ : Delegation.Row babyBearModulus).writeToken
      (⟨.blakeRound,w⟩ : Delegation.Row babyBearModulus).ports[i]).time = Clock.encode time) :
    ∃ next, RV.calls [.blakeRound] (before.setPC before.pc) = some next ∧
      RV.Same next ((ScheduledWrites.execute before (foot.writes time)).setPC (before.pc+4)) := by
  have bounds := Blake2Round.Proofs.native_memory_write_rule (by decide) (by decide) holds foot.all_reads_bounded
  have history := foot.native_history time cells before consistent aligned covered fits clock
    (fun i => bounds _ (Array.getElem_mem i.isLt))
  apply Blake2Round.Mask.Proofs.rv_native_round_call holds foot.all_reads_bounded
    (fun port member => by
      obtain ⟨cell,_,observed⟩ := foot.all_ports time cells before consistent aligned covered port member
      exact ⟨cell,observed⟩) foot.address_unique history (List.reverse_perm _) aligned before.pc

end Airbender.Trace.Construction.WorkerSchedule

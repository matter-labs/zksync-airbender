module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Caller.Construction.Completeness
public import Proven.Trace.Construction.FieldProgram
public import Proven.Trace.Construction.TimedMemory
public import Human.Circuits.UnifiedReduced.Delegation
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Trace Trace.Construction Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The first and final architectural ports alias x0. The virtual request reads
    its mandatory empty predecessor, and has no architectural memory cell. -/
def previous (image : TimedMemory.Image) (time : Nat) : Fin 3 → Nat :=
  ![(image (.register 0)).1,0,time]

def parameters (before : RV.State) (image : TimedMemory.Image) (time : Nat) : Parameters where
  pc := before.pc.toNat
  time := time
  registers _ := 0
  previous := previous image time

def logical (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind) :
    Nat → ZMod babyBearModulus := (frame (parameters before image time) kind.csr.toNat).apply assignment

def entry (before : RV.State) (kind : RV.DelegationKind) : RVMachineProgramEntry :=
  ⟨before.pc,RV.read before.rom before.pc 4,⟨.unified,0,kind.csr.toNat,0,⟨0,0⟩,128,0⟩⟩

theorem csr_bound (kind : RV.DelegationKind) : kind.csr.toNat < babyBearModulus :=
  lt_trans kind.csr.isLt (by decide)

theorem source_holds_at (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind)
    (history : TimedMemory.Before image time) (pcFits : before.pc.toNat+4 < 4294967296)
    (aligned : time%4 = 0) (fits : time+4 < 524288*524288) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (logical before image time kind))
      (UnifiedReduced.importedConstraints (Setup.tableWith (ROM.wordsRV before)) ++
        UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply source_holds (parameters before image time) kind.csr.toNat
    (lt_trans kind.csr.isLt (by decide)) rfl pcFits aligned fits
  intro i
  fin_cases i
  · exact history (.register 0)
  · change 0 < time+1; omega
  · change time < time+2; omega

theorem query (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind) :
    nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns UnifiedReduced.importedConstraintsDecoderColumns
      (logical before image time kind) =
      ((entry before kind).data.row before.pc).map (fun (n : Nat) => (n : ZMod babyBearModulus)) := by
  kernel_rfl

theorem entry_built (before after : RV.State) (kind : RV.DelegationKind)
    (admitted : RVMachineConfig.unified.admitsDelegation kind = true)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate kind))
    (stepped : RV.stepAt RV.ROM_END before = some after) :
    rvMachineProgramEntryWith .unified before before.pc = some (entry before kind) := by
  apply FieldProgram.entry_built_metadata .babyBear before after (.delegate kind)
  · simp [rvMachineDecoderFields,rvMachineExtraFields,admitted,RVMachineConfig.arithmeticFamily]
  · exact fetched
  · exact stepped

theorem start (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind) :
    (⟨.machine,logical before image time kind⟩ : Row babyBearModulus UnifiedFamily).start =
      PCState.boundary before.pc (Clock.encode time) := rfl

theorem finish (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind)
    (pcFits : before.pc.toNat+4 < 4294967296) :
    (⟨.machine,logical before image time kind⟩ : Row babyBearModulus UnifiedFamily).finish =
      PCState.boundary (BitVec.ofNat 32 (before.pc.toNat+4)) (Clock.encode (time+4)) := by
  change (⟨(((before.pc.toNat+4)%65536 : Nat),((before.pc.toNat+4)/65536 : Nat)),Clock.encode (time+4)⟩ : PCState.State babyBearModulus) = _
  simp only [PCState.boundary,PCState.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pcFits,Arithmetic.limbBase]

/-- The full CSR and actual in-cycle invocation clock agree with the worker request. -/
theorem request (before : RV.State) (image : TimedMemory.Image) (time : Nat) (kind : RV.DelegationKind)
    (aligned : time%4 = 0) : Caller.request (logical before image time kind) =
      (⟨kind.csr.toNat,Clock.encode (time+1)⟩ : Delegation.Requests.Request babyBearModulus) := by
  change (⟨((kind.csr.toNat : Nat) : ZMod babyBearModulus).val,
    (((time%524288 : Nat) : ZMod babyBearModulus)+1,((time/524288 : Nat) : ZMod babyBearModulus))⟩ :
      Delegation.Requests.Request babyBearModulus) = _
  rw [ZMod.val_natCast_of_lt (csr_bound kind)]
  have clock := Clock.access_no_carry time 1 aligned (by decide)
  simp only [Clock.encode,clock.1,clock.2,Nat.cast_add,Nat.cast_one]

end Airbender.UnifiedReduced.Caller.Construction

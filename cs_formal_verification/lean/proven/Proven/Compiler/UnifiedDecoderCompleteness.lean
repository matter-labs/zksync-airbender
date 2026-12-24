module
public import Proven.Compiler.UnifiedSetupCompleteness
public import Proven.Compiler.ProgramMembership

@[expose] public section
namespace Airbender.Compiler.NativePublicSetup.Completeness
open Trace NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

private theorem nine_toList (row : Vector F 9) :
    row.toList = [row[0],row[1],row[2],row[3],row[4],row[5],row[6],row[7],row[8]] := by
  have eta : row = #v[row[0],row[1],row[2],row[3],row[4],row[5],row[6],row[7],row[8]] := by
    apply Vector.ext
    intro i bound
    interval_cases i <;> rfl
  rw [eta]
  rfl

/-- The unified capture retains all nine public decoder fields. -/
theorem unified_mask (row : Vector F 9) : maskRow .unified row = row.toList := by
  unfold maskRow
  rw [Metadata.columns_binding, nine_toList]
  rfl

theorem generic_decoder (initial : RV.State) (program : List RVMachineProgramEntry)
    (family : RVMachineDecoderFamily) (index : Nat)
    (afterFixed : Metadata.offset family ≤ index)
    (inside : index - Metadata.offset family < decoderCapacity) :
    genericRow family initial program index = decoderRow family program (index - Metadata.offset family) := by
  dsimp only [genericRow]
  rw [Metadata.offset_binding, ite_eq_right (Nat.not_lt.mpr afterFixed), ite_eq_left inside]

theorem unified_decoder_at (program : List RVMachineProgramEntry) (entry : RVMachineProgramEntry)
    (index : Nat) (family : entry.data.family = .unified)
    (slot : rvMachineProgramSlot program index = some entry) :
    ((entry.data.row entry.pc).map (fun (n : Nat) => (n : F))).toList ++ [46] = decoderRow .unified program index := by
  dsimp only [decoderRow]
  rw [slot]
  simp only [Option.map_some, Option.getD_some, tagged, ↓reduceIte]
  dsimp only [programRow]
  rw [ite_eq_left family, unified_mask]

/-- A genuine populated ROM slot constructs the enabled native decoder lookup.
    No accepted native query is assumed. -/
theorem unified_decoder (initial : RV.State) (program : List RVMachineProgramEntry)
    (entry : RVMachineProgramEntry) (family : entry.data.family = .unified)
    (bounded : entry.pc.toNat < 4194304)
    (slot : rvMachineProgramSlot program (entry.pc.toNat / 4) = some entry) :
    ∃ nativeIndex, ((entry.data.row entry.pc).map (fun (n : Nat) => (n : F))).toList ++ [46] =
      rows initial program .unified 0 nativeIndex := by
  let nativeIndex := unifiedNativeIndex ⟨2097537 + entry.pc.toNat / 4,by omega⟩
  have generic := generic_decoder initial program .unified (2097537 + entry.pc.toNat / 4)
    (by change 2097537 ≤ 2097537 + entry.pc.toNat / 4; omega)
    (by change 2097537 + entry.pc.toNat / 4 - 2097537 < 1048576; omega)
  simp only [Metadata.offset, Nat.add_sub_cancel_left] at generic
  exact ⟨nativeIndex, (unified_decoder_at program entry _ family slot).trans
    (generic.symm.trans (unified_rows_generic initial program nativeIndex).symm)⟩

end Airbender.Compiler.NativePublicSetup.Completeness

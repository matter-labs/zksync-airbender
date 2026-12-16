module
public import Proven.Compiler.UnifiedSetupCompleteness.Inverse000
public import Proven.Compiler.UnifiedSetupCompleteness.Inverse001
public import Proven.Compiler.UnifiedSetupCompleteness.Inverse002

@[expose] public section
namespace Airbender.Compiler.NativePublicSetup.Completeness
open Trace NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem unifiedInverse_right (index : Fin 2097537) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have bound := index.isLt
  by_cases zero : index.val = 0
  · exact inverse_region0 index zero

  by_cases r1 : index.val < 257
  · exact inverse_region1 index ⟨by omega, r1⟩

  by_cases r2 : index.val < 196865
  · exact inverse_region2 index ⟨by omega, r2⟩

  by_cases r3 : index.val < 262401
  · exact inverse_region3 index ⟨by omega, r3⟩

  by_cases r4 : index.val < 524545
  · exact inverse_region4 index ⟨by omega, r4⟩

  by_cases r5 : index.val < 655617
  · exact inverse_region5 index ⟨by omega, r5⟩

  by_cases r6 : index.val < 721153
  · exact inverse_region6 index ⟨by omega, r6⟩

  by_cases r7 : index.val < 786689
  · exact inverse_region7 index ⟨by omega, r7⟩

  by_cases r8 : index.val < 786817
  · exact inverse_region8 index ⟨by omega, r8⟩

  by_cases r9 : index.val < 1048961
  · exact inverse_region9 index ⟨by omega, r9⟩

  exact inverse_region10 index ⟨by omega, bound⟩

theorem unified_generic_fixed (initial : RV.State) (program : List RVMachineProgramEntry)
    (index : Nat) (bounded : index < 2097537) :
    genericRow .unified initial program index = fixedRow .unified (ROM.wordsRV initial) index := by
  dsimp only [genericRow]
  rw [Metadata.offset_binding]
  exact ite_eq_left bounded

theorem unified_fixed_at (words : Nat → BitVec 32) (index : Fin 2097537) :
    fixedRow .unified words index.val =
      ((UnifiedReduced.Setup.rowWith words (NativeFixedRows.unifiedIndex index)).map (fun (n : Nat) => (n : F))).toList := by
  have finIndex : Fin.ofNat 2097537 index.val = index := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt index.isLt
  simp only [fixedRow, finIndex, NativeFixedRows.unified, Vector.toList_map]

theorem unified_fixed_native (initial : RV.State) (program : List RVMachineProgramEntry) (index : Fin 2097537) :
    ∃ nativeIndex, ((UnifiedReduced.Setup.rowWith (ROM.wordsRV initial) (NativeFixedRows.unifiedIndex index)).map
      (fun (n : Nat) => (n : F))).toList = rows initial program .unified 0 nativeIndex := by
  refine ⟨unifiedNativeIndex ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩, ?_⟩
  exact ((unified_fixed_at (ROM.wordsRV initial) index).symm.trans
    (unified_generic_fixed initial program index.val index.isLt).symm).trans
    (unified_rows_generic initial program
      (unifiedNativeIndex ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩)).symm

/-- Every retained fixed or ROM row occurs at an actual native public index. -/
theorem unified_fixed (initial : RV.State) (program : List RVMachineProgramEntry) (index : Fin 2097537) :
    ∃ nativeIndex, ((UnifiedReduced.Setup.rowWith (ROM.wordsRV initial) index).map (fun (n : Nat) => (n : F))).toList =
      rows initial program .unified 0 nativeIndex := by
  have result := unified_fixed_native initial program (unifiedInverse index)
  simpa only [unifiedInverse_right] using result

/-- Source range witnesses give genuine native setup indices. -/
theorem unified_range16 (initial : RV.State) (program : List RVMachineProgramEntry) (index : Fin 65536) :
    ∃ nativeIndex, [(index.val : F)] = rows initial program .unified 1 nativeIndex := by
  refine ⟨⟨index.val, by rw [unified_trace_length]; have := index.isLt; omega⟩, ?_⟩
  change [(index.val : F)] = [if index.val < 65536 then (index.val : F) else 0]
  rw [ite_eq_left index.isLt]

theorem unified_timestamp (initial : RV.State) (program : List RVMachineProgramEntry) (index : Fin 524288) :
    ∃ nativeIndex, [(index.val : F)] = rows initial program .unified 2 nativeIndex := by
  refine ⟨⟨index.val, by rw [unified_trace_length]; have := index.isLt; omega⟩, ?_⟩
  change [(index.val : F)] = [if index.val < 524288 then (index.val : F) else 0]
  rw [ite_eq_left index.isLt]

end Airbender.Compiler.NativePublicSetup.Completeness

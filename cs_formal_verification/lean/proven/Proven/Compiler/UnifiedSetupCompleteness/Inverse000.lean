module
public import Proven.Compiler.UnifiedSetupCompleteness.Data

@[expose] public section
namespace Airbender.Compiler.NativePublicSetup.Completeness
set_option warningAsError true

theorem inverse_region0 (index : Fin 2097537) (region : index.val = 0) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 0 := by
    dsimp only [unifiedInverse]
    rw [ite_eq_left region]
  apply Fin.ext
  simpa only [NativeFixedRows.unifiedIndex, chosen, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff] using region.symm

theorem inverse_region1 (index : Fin 2097537) (region : 1 ≤ index.val ∧ index.val < 257) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 196609 + (index.val - 1) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem inverse_region2 (index : Fin 2097537) (region : 257 ≤ index.val ∧ index.val < 196865) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 1900929 + (index.val - 257) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

theorem inverse_region3 (index : Fin 2097537) (region : 196865 ≤ index.val ∧ index.val < 262401) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 262401 + (index.val - 196865) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

end Airbender.Compiler.NativePublicSetup.Completeness

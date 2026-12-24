module
public import Proven.Compiler.UnifiedSetupCompleteness.Data

@[expose] public section
namespace Airbender.Compiler.NativePublicSetup.Completeness
set_option warningAsError true

theorem inverse_region4 (index : Fin 2097537) (region : 262401 ≤ index.val ∧ index.val < 524545) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 327937 + (index.val - 262401) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem inverse_region5 (index : Fin 2097537) (region : 524545 ≤ index.val ∧ index.val < 655617) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 1 + (index.val - 524545) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem inverse_region6 (index : Fin 2097537) (region : 655617 ≤ index.val ∧ index.val < 721153) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 196865 + (index.val - 655617) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem inverse_region7 (index : Fin 2097537) (region : 721153 ≤ index.val ∧ index.val < 786689) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 131073 + (index.val - 721153) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

end Airbender.Compiler.NativePublicSetup.Completeness

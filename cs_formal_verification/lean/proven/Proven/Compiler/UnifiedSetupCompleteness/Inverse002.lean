module
public import Proven.Compiler.UnifiedSetupCompleteness.Data

@[expose] public section
namespace Airbender.Compiler.NativePublicSetup.Completeness
set_option warningAsError true

theorem inverse_region8 (index : Fin 2097537) (region : 786689 ≤ index.val ∧ index.val < 786817) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 1900801 + (index.val - 786689) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem inverse_region9 (index : Fin 2097537) (region : 786817 ≤ index.val ∧ index.val < 1048961) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 1638657 + (index.val - 786817) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left region.2]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem inverse_region10 (index : Fin 2097537) (region : 1048961 ≤ index.val ∧ index.val < 2097537) :
    NativeFixedRows.unifiedIndex (unifiedInverse index) = index := by
  have chosen : (unifiedInverse index).val = 590081 + (index.val - 1048961) := by
    dsimp only [unifiedInverse]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  apply Fin.ext
  simp only [NativeFixedRows.unifiedIndex, chosen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

end Airbender.Compiler.NativePublicSetup.Completeness

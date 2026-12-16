module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.SetupMetadata
public import Proven.Compiler.CPUWitnesses.Common

@[expose] public section
namespace Airbender.Compiler.NativePublicSetup.Completeness
open Trace NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- The native fixed-table permutation is inverted without enumerating its rows. -/
def unifiedInverse (index : Fin 2097537) : Fin 2097537 :=
  let n := index.val
  ⟨if n = 0 then 0
    else if n < 257 then 196609 + (n - 1)
    else if n < 196865 then 1900929 + (n - 257)
    else if n < 262401 then 262401 + (n - 196865)
    else if n < 524545 then 327937 + (n - 262401)
    else if n < 655617 then 1 + (n - 524545)
    else if n < 721153 then 196865 + (n - 655617)
    else if n < 786689 then 131073 + (n - 721153)
    else if n < 786817 then 1900801 + (n - 786689)
    else if n < 1048961 then 1638657 + (n - 786817)
    else 590081 + (n - 1048961), by
      have bound := index.isLt
      dsimp only [n]
      split_ifs <;> omega⟩

theorem unified_trace_length : (NativeLookups.circuitFor .unified).trace_len = 8388608 := by
  kernel_rfl


/-- Transport a numeric setup index through the checked captured extent. -/
noncomputable def unifiedNativeIndex (index : Fin 8388608) : NativeSetupIndex .unified :=
  Fin.cast unified_trace_length.symm index

theorem unifiedNativeIndex_value (index : Fin 8388608) : (unifiedNativeIndex index).val = index.val := rfl

theorem rows_generic (initial : RV.State) (program : List RVMachineProgramEntry)
    (family : RVMachineDecoderFamily) (index : NativeSetupIndex family) : rows initial program family 0 index =
      genericRow family initial program index.val := by
  simp only [rows, Fin.val_zero, ↓reduceIte]

theorem unified_rows_generic (initial : RV.State) (program : List RVMachineProgramEntry)
    (index : NativeSetupIndex .unified) : rows initial program .unified 0 index =
      genericRow .unified initial program index.val := rows_generic initial program .unified index

end Airbender.Compiler.NativePublicSetup.Completeness

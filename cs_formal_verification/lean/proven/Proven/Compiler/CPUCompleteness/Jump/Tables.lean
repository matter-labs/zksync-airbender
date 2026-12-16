module
public import Proven.Compiler.CPUCompleteness.Jump.Conditional
public import Proven.Compiler.CPUCompleteness.Common.PublicTables

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open Trace NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def fixedTuple (a b c tag : Nat) : List F := [a,b,c,0,0,0,0,0,0,tag]

theorem fixed_member (initial : RV.State) (program : List RVMachineProgramEntry) (index : Fin 4456448) :
    ∃ nativeIndex, (NativeFixedRows.jumpBranch index).toList.map (fun n : Nat => (n : F)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 nativeIndex := by
  obtain ⟨nativeIndex,member⟩ := Common.fixed_member initial program (.pooled .jumpBranchSlt) index
  refine ⟨nativeIndex,?_⟩
  have same : Fin.ofNat 4456448 index.val = index := by apply Fin.ext; exact Nat.mod_eq_of_lt index.isLt
  simpa only [NativePublicSetup.fixedRow,same] using member

theorem zero_member (initial : RV.State) (program : List RVMachineProgramEntry) (key : Nat) (bound : key < 131072) :
    ∃ index, fixedTuple key (if key = 0 then 1 else 0) 0 1 =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program ⟨key,by omega⟩
  refine ⟨index,?_⟩
  simpa [fixedTuple,NativeFixedRows.jumpBranch,bound] using member

theorem cleanup_member (initial : RV.State) (program : List RVMachineProgramEntry) (key : Nat) (bound : key < 65536) :
    ∃ index, fixedTuple key (key/2%2) (key-key%4) 2 =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program ⟨131072+key,by omega⟩
  refine ⟨index,?_⟩
  have before : ¬131072+key < 131072 := by omega
  have inside : 131072+key < 196608 := by omega
  simpa [fixedTuple,NativeFixedRows.jumpBranch,before,inside] using member

theorem sign_member (initial : RV.State) (program : List RVMachineProgramEntry) (key : Nat) (bound : key < 65536) :
    ∃ index, fixedTuple key (key/32768) 0 5 =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program ⟨196608+key,by omega⟩
  refine ⟨index,?_⟩
  have first : ¬196608+key < 131072 := by omega
  have second : ¬196608+key < 196608 := by omega
  have inside : 196608+key < 262144 := by omega
  simpa [fixedTuple,NativeFixedRows.jumpBranch,first,second,inside] using member

theorem conditional_member (initial : RV.State) (program : List RVMachineProgramEntry) (key : Nat) (bound : key < 4194304) :
    ∃ index, fixedTuple key (Verification.conditionalValue key) 0 31 =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program ⟨262144+key,by omega⟩
  refine ⟨index,?_⟩
  have first : ¬262144+key < 131072 := by omega
  have second : ¬262144+key < 196608 := by omega
  have third : ¬262144+key < 262144 := by omega
  simpa [fixedTuple,NativeFixedRows.jumpBranch,first,second,third] using member

end Airbender.Compiler.CPUCompleteness.Jump

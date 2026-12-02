module
public import Proven.Compiler.CPUCompleteness.Common.PublicTables
public import Proven.Compiler.CPUCompleteness.MulDiv.Natural

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem fixed_member (initial : RV.State) (program : List RVMachineProgramEntry) (index : Fin 270336) :
    ∃ nativeIndex, (NativeFixedRows.mulDiv index).toList.map (fun n : Nat => (n : F)) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 0 nativeIndex := by
  obtain ⟨nativeIndex,member⟩ := Common.fixed_member initial program (.pooled .mulDiv) index
  have reduced : Fin.ofNat 270336 index.val = index := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt index.isLt
  exact ⟨nativeIndex,by simpa only [NativePublicSetup.fixedRow,reduced] using member⟩

theorem byte_row (key : Nat) (bound : key < 65536) :
    NativeFixedRows.mulDiv ⟨204800+key,by omega⟩ = #v[key,key%256,0,0,0,0,0,0,41] := by
  have first : ¬204800+key < 131072 := by omega
  have second : ¬204800+key < 196608 := by omega
  have third : ¬204800+key < 204800 := by omega
  simp [NativeFixedRows.mulDiv,first,second,third]

theorem byte_member (initial : RV.State) (program : List RVMachineProgramEntry) (key : Nat) (bound : key < 65536) :
    ∃ index, [(key : F),(key%256 : Nat),0,0,0,0,0,0,41] =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program ⟨204800+key,by omega⟩
  rw [byte_row key bound] at member
  exact ⟨index,member⟩

theorem carry_row (carry : Nat) (bound : carry < 8192) :
    NativeFixedRows.mulDiv ⟨196608+carry,by omega⟩ = #v[carry,0,0,0,0,0,0,0,26] := by
  have first : ¬196608+carry < 131072 := by omega
  have second : ¬196608+carry < 196608 := by omega
  have third : 196608+carry < 204800 := by omega
  simp [NativeFixedRows.mulDiv,first,second,third]

theorem carry_member (initial : RV.State) (program : List RVMachineProgramEntry) (carry : Nat) (bound : carry < 8192) :
    ∃ index, [(carry : F),0,0,0,0,0,0,0,26] =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program ⟨196608+carry,by omega⟩
  rw [carry_row carry bound] at member
  exact ⟨index,member⟩

theorem zero_row (key : Nat) (bound : key < 131072) :
    NativeFixedRows.mulDiv ⟨key,by omega⟩ = #v[key,if key = 0 then 1 else 0,0,0,0,0,0,0,1] := by
  simp [NativeFixedRows.mulDiv,bound]

theorem zero_member (initial : RV.State) (program : List RVMachineProgramEntry) (key : Nat) (bound : key < 131072) :
    ∃ index, [(key : F),if key = 0 then 1 else 0,0,0,0,0,0,0,1] =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program ⟨key,by omega⟩
  rw [zero_row key bound] at member
  refine ⟨index,?_⟩
  by_cases zero : key = 0 <;> simpa [zero] using member

end Airbender.Compiler.CPUCompleteness.MulDiv

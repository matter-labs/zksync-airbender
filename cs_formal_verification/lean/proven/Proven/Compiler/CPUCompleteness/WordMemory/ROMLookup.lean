module
public import Proven.Compiler.CPUCompleteness.WordMemory.Views
public import Proven.Compiler.CPUCompleteness.Common.PublicTables
public import Proven.UnifiedReduced.Standard.Construction.Memory.Pooled

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The standalone word table omits the unified tuple's penultimate padding zero. -/
def omitPadding (row : List F) : List F := row.take 8 ++ row.drop 9

theorem rom_view (rom : Nat → BitVec 32) (logical : Nat → F) :
    CPUWitnesses.WordMemory.sourceFields12 (project logical) =
      omitPadding ((Modular.FrameConstruction.pooledLookup .babyBear rom 0).entry.toList.map
        (Expression.eval (Verification.environment logical))) := by
  have view : (Modular.FrameConstruction.pooledLookup .babyBear rom 0).entry.toList.map
      (Expression.eval (Verification.environment logical)) =
      [logical 83,logical 84,logical 85,0,0,0,0,0,0,logical 82] := by
    dsimp only [Modular.FrameConstruction.pooledLookup]
    dsimp only [Vector.toList]
    op_index
    simp [Expression.eval,Verification.environment]
  rw [view]
  norm_num [CPUWitnesses.WordMemory.sourceFields12,Import.expression,Import.sum,Import.product,Import.constant,
    omitPadding,Expression.eval,Verification.environment,project,targetSymbol,indices,symbol,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem fixed_member (initial : RV.State) (program : List RVMachineProgramEntry) (index : Fin 1048577) :
    ∃ nativeIndex, (NativeFixedRows.wordMemory (ROM.wordsRV initial) index).toList.map (fun n : Nat => (n : F)) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 nativeIndex := by
  obtain ⟨nativeIndex,member⟩ := Common.fixed_member initial program (.pooled .wordMemory) index
  refine ⟨nativeIndex,?_⟩
  have same : Fin.ofNat 1048577 index.val = index := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt index.isLt
  simpa only [NativePublicSetup.fixedRow,same] using member

theorem rom_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (store : Bool) (s : Modular.FrameConstruction.Parameters) (args : Standard.Construction.Memory.Arguments)
    (aligned : Standard.Construction.Memory.address args % 4 = 0) :
    ∃ index, CPUWitnesses.WordMemory.sourceFields12
        (project (Standard.Construction.Memory.assignment .babyBear store (ROM.wordsRV initial) s args)) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index := by
  rw [rom_view (ROM.wordsRV initial),Standard.Construction.Memory.query]
  rcases Standard.Construction.Memory.gate_bit .babyBear store args with off | on
  · obtain ⟨index,member⟩ := fixed_member initial program 0
    refine ⟨index,?_⟩
    simpa [omitPadding,Standard.Construction.Memory.pooledTarget,off,NativeFixedRows.wordMemory] using member
  · have load : store = false := by
      cases store
      · rfl
      · simp [Standard.Construction.Memory.gate] at on
    have r : Standard.Construction.Memory.romBit .babyBear args = 1 := by
      simpa only [Standard.Construction.Memory.gate,load,Bool.false_eq_true,↓reduceIte] using on
    have inside : Standard.Construction.Memory.address args / 65536 < 64 := by
      unfold Standard.Construction.Memory.romBit at r
      split at r
      · assumption
      · cases r
    have bound : Standard.Construction.Memory.address args / 4 < 1048576 := by omega
    let index : Fin 1048577 := ⟨Standard.Construction.Memory.address args/4+1,by omega⟩
    obtain ⟨nativeIndex,member⟩ := fixed_member initial program index
    refine ⟨nativeIndex,?_⟩
    have word : Standard.Construction.Memory.output .babyBear store (ROM.wordsRV initial) args =
        ROM.wordsRV initial (Standard.Construction.Memory.address args/4) := by
      simp [Standard.Construction.Memory.output,load,r]
    have addr : 4*(Standard.Construction.Memory.address args/4) = Standard.Construction.Memory.address args := by omega
    simpa [omitPadding,Standard.Construction.Memory.pooledTarget,on,word,NativeFixedRows.wordMemory,index,
      Arithmetic.Word.ofBitVec,Arithmetic.limbBase,addr] using member

end Airbender.Compiler.CPUCompleteness.WordMemory

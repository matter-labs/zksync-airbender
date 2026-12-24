module
public import Proven.Compiler.CPUCompleteness.Shift.LookupViews
public import Proven.Compiler.CPUCompleteness.Shift.Tables
public import Proven.Compiler.CPUCompleteness.Shift.Compatibility
public import Proven.UnifiedReduced.Standard.Construction.Binary.Pooled
public import Proven.UnifiedReduced.Standard.Construction.Shift.Pooled

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def binaryTuple (mode : Binary.Mode) (args : Binary.Arguments) (slot : Fin 5) : Vector Nat 10 :=
  if slot.val = 0 then #v[0,0,0,0,0,0,0,0,0,3] else
    let j : Fin 4 := ⟨slot.val-1,by have bound := slot.isLt; omega⟩
    Binary.nativeRow mode (Binary.byte args.first j) (Binary.byte args.second j)

def immediateTuple (mode : Binary.Mode) (args : BinaryImmediate.Arguments) (slot : Fin 5) : Vector Nat 10 :=
  if slot.val = 0 then #v[BinaryImmediate.immediateByte args 1,BinaryImmediate.sign args,0,0,0,0,0,0,0,3]
  else binaryTuple mode (BinaryImmediate.helperArguments args) slot

def shiftTuple (mode : Standard.Construction.Shift.Mode) (args : Standard.Construction.Shift.Arguments)
    (slot : Fin 5) : Vector Nat 10 :=
  if slot.val = 0 then Standard.Construction.Shift.helperTuple
    (Binary.byte (Standard.Construction.Shift.readSecond mode args) 0)
    (Binary.byte (Standard.Construction.Shift.readSecond mode args) 1)
  else
    let j : Fin 4 := ⟨slot.val-1,by have bound := slot.isLt; omega⟩
    #v[j.val,(Binary.byte args.first j).toNat,Standard.Construction.Shift.amount mode args,mode.tag,
      Standard.Construction.Shift.part mode args j 0,Standard.Construction.Shift.part mode args j 1,
      Standard.Construction.Shift.part mode args j 2,Standard.Construction.Shift.part mode args j 3,0,9]

theorem binary_rows (mode : Binary.Mode) (args : Binary.Arguments) (slot : Fin 5) :
    ∃ index : Fin 524545, binaryTuple mode args slot = Verification.shiftBinopRow index := by
  by_cases zero : slot.val = 0
  · refine ⟨1,?_⟩
    simp only [binaryTuple,zero,↓reduceIte]
    kernel_rfl
  · simpa only [binaryTuple,zero,↓reduceIte] using (Binary.native_fixed_row mode
      (Binary.byte args.first ⟨slot.val-1,by have bound := slot.isLt; omega⟩)
      (Binary.byte args.second ⟨slot.val-1,by have bound := slot.isLt; omega⟩))

theorem immediate_rows (mode : Binary.Mode) (args : BinaryImmediate.Arguments) (slot : Fin 5) :
    ∃ index : Fin 524545, immediateTuple mode args slot = Verification.shiftBinopRow index := by
  by_cases zero : slot.val = 0
  · simpa only [immediateTuple,zero,↓reduceIte] using BinaryImmediate.native_sign_row args
  · simpa only [immediateTuple,zero,↓reduceIte] using binary_rows mode (BinaryImmediate.helperArguments args) slot

theorem shift_rows (mode : Standard.Construction.Shift.Mode) (args : Standard.Construction.Shift.Arguments) (slot : Fin 5) :
    ∃ index : Fin 524545, shiftTuple mode args slot = Verification.shiftBinopRow index := by
  by_cases zero : slot.val = 0
  · simpa only [shiftTuple,zero,↓reduceIte] using Standard.Construction.Shift.native_helper_row
      (Binary.byte (Standard.Construction.Shift.readSecond mode args) 0)
      (Binary.byte (Standard.Construction.Shift.readSecond mode args) 1)
  · let j : Fin 4 := ⟨slot.val-1,by have bound := slot.isLt; omega⟩
    obtain ⟨index,eq⟩ := Standard.Construction.Shift.native_fixed_row j (Binary.byte args.first j)
      (Standard.Construction.Shift.amountIndex mode args) (Standard.Construction.Shift.tagIndex mode)
    refine ⟨index,?_⟩
    rw [Standard.Construction.Shift.tuple_parts] at eq
    simpa only [shiftTuple,zero,↓reduceIte,j] using eq

theorem binary_lookups (initial : RV.State) (program : List RVMachineProgramEntry) (mode : Binary.Mode)
    (s : Modular.FrameConstruction.Parameters) (args : Binary.Arguments) (slot : Fin 5) :
    ∃ index, fixedFields (binaryMode mode) (Binary.assignment .babyBear mode s args) slot =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index := by
  have query : sourcePool (Binary.assignment .babyBear mode s args) slot = Binary.target .babyBear mode args slot :=
    Vector.toList_inj.mp ((pool_view _ slot).symm.trans (Binary.query .babyBear (fun _ => 0) mode s args slot))
  have retagged : retag (binaryMode mode) slot (Binary.target .babyBear mode args slot) =
      (binaryTuple mode args slot).map (fun n : Nat => (n : F)) := by
    cases mode <;> fin_cases slot <;> kernel_rfl
  obtain ⟨index,member⟩ := native_fixed_member initial program _ (binary_rows mode args slot)
  refine ⟨index,?_⟩
  rw [fixed_view,query,retagged,Vector.toList_map]
  exact member

theorem immediate_lookups (initial : RV.State) (program : List RVMachineProgramEntry) (mode : Binary.Mode)
    (s : Modular.FrameConstruction.Parameters) (args : BinaryImmediate.Arguments) (slot : Fin 5) :
    ∃ index, fixedFields (binaryMode mode) (BinaryImmediate.assignment .babyBear mode s args) slot =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index := by
  have query : sourcePool (BinaryImmediate.assignment .babyBear mode s args) slot = BinaryImmediate.target .babyBear mode args slot :=
    Vector.toList_inj.mp ((pool_view _ slot).symm.trans (BinaryImmediate.query .babyBear (fun _ => 0) mode s args slot))
  have retagged : retag (binaryMode mode) slot (BinaryImmediate.target .babyBear mode args slot) =
      (immediateTuple mode args slot).map (fun n : Nat => (n : F)) := by
    cases mode <;> fin_cases slot <;> kernel_rfl
  obtain ⟨index,member⟩ := native_fixed_member initial program _ (immediate_rows mode args slot)
  refine ⟨index,?_⟩
  rw [fixed_view,query,retagged,Vector.toList_map]
  exact member

theorem shift_lookups (initial : RV.State) (program : List RVMachineProgramEntry) (mode : Standard.Construction.Shift.Mode)
    (s : Modular.FrameConstruction.Parameters) (args : Standard.Construction.Shift.Arguments) (slot : Fin 5) :
    ∃ index, fixedFields .shift (Standard.Construction.Shift.assignment .babyBear mode s args) slot =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index := by
  have query : sourcePool (Standard.Construction.Shift.assignment .babyBear mode s args) slot = Standard.Construction.Shift.target .babyBear mode args slot :=
    Vector.toList_inj.mp ((pool_view _ slot).symm.trans (Standard.Construction.Shift.query .babyBear (fun _ => 0) mode s args slot))
  have retagged : retag .shift slot (Standard.Construction.Shift.target .babyBear mode args slot) =
      (shiftTuple mode args slot).map (fun n : Nat => (n : F)) := by
    fin_cases slot <;> kernel_rfl
  obtain ⟨index,member⟩ := native_fixed_member initial program _ (shift_rows mode args slot)
  refine ⟨index,?_⟩
  rw [fixed_view,query,retagged,Vector.toList_map]
  exact member

end Airbender.Compiler.CPUCompleteness.Shift

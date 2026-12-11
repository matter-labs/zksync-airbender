module
public import Proven.Compiler.CPUCompleteness.WordMemory.Complete

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory.Witness
set_option warningAsError true
set_option maxRecDepth 32768

/-- Distinct ROM and shadow-RAM words exercise the physical read/refresh path. -/
def loadBefore : RV.State where
  pc := 65532
  regFile _ := 0
  rom address := if address.toNat < 4 then
    (0xdeadbeef#32).extractLsb' (8*address.toNat) 8 else
    if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
      (0x0000a183#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem address := if address.toNat < 4 then (0x12345678#32).extractLsb' (8*address.toNat) 8 else 0

def loadAfter : RV.State := (loadBefore.setReg 3 0xdeadbeef).nextInstr

theorem load_inputs : Inputs (.load 4 true 3 1 0) loadBefore loadAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem load : WordLoadCompletenessSatisfiableClaim :=
  ⟨loadBefore,loadAfter,by decide,load_inputs,rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    load_complete 3 1 0 (by decide) _ _ _ _ load_inputs⟩

/-- An actual RAM-changing SW with a nonzero predecessor word. -/
def storeBefore : RV.State where
  pc := 65532
  regFile r := if r = 1 then 4194304 else if r = 2 then 0x10203040 else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x0020a023#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem address := if 4194304 ≤ address.toNat ∧ address.toNat < 4194308 then
    (0x55667788#32).extractLsb' (8*(address.toNat-4194304)) 8 else 0

def storeAfter : RV.State := (storeBefore.store 4194304 0x10203040 4).nextInstr

theorem store_inputs : Inputs (.store 4 2 1 0) storeBefore storeAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem store : WordStoreCompletenessSatisfiableClaim :=
  ⟨storeBefore,storeAfter,store_inputs,rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    store_complete 2 1 0 _ _ _ _ store_inputs⟩

end Airbender.Compiler.CPUCompleteness.WordMemory.Witness

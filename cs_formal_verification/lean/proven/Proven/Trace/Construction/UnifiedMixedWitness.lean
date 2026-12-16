module
import all Mathlib.Data.List.Sort
public import Human.Trace.UnifiedReduced.BabyBearCompleteness
public import Proven.Trace.Construction.UnifiedWindows
public import Proven.Trace.Construction.Execution
public import Proven.Trace.Construction.CanonicalProgram
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedMixedWitness
open Arithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def code : List (BitVec 32) := [0x00400537,0x08050593,0x0c000613,0x7ca01073,0x7c001373]

def initial : RV.State where
  pc := 0
  regFile _ := 0
  rom address := (code.getD (address.toNat/4) 0).extractLsb' (8*(address.toNat%4)) 8
  mem _ := 0
  input := [7,8]

def first : RV.State := (initial.setReg 10 0x400000).nextInstr
def second : RV.State := (first.setReg 11 0x400080).nextInstr
def third : RV.State := (second.setReg 12 192).nextInstr
def fourth : RV.State := (RV.stepAt RV.ROM_END third).getD third
def after : RV.State := {(fourth.setReg 6 7).nextInstr with input := [8]}

theorem step1 : RV.stepAt RV.ROM_END initial = some first := by kernel_rfl
theorem step2 : RV.stepAt RV.ROM_END first = some second := by kernel_rfl
theorem step3 : RV.stepAt RV.ROM_END second = some third := by kernel_rfl
theorem step4 : RV.stepAt RV.ROM_END third = some fourth := by kernel_rfl
theorem step5 : RV.stepAt RV.ROM_END fourth = some after := by kernel_rfl

theorem execution : Execution RV.ROM_END initial [first,second,third,fourth,after] after :=
  .snoc (.snoc (.snoc (.snoc (.snoc .nil step1) step2) step3) step4) step5

theorem run : RV.runAt RV.ROM_END 5 initial = some after := run_of_execution execution

theorem bigint_abi : (ArchitecturalWorker.Spec.bigint .copy true).Admissible BabyBear.trackedCells third := by
  constructor
  · change Word.ofBitVec (third.getReg 12) = ⟨192,0⟩
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i
    all_goals first
      | exact UnifiedBoundary.register_mem _
      | exact UnifiedBoundary.ram_mem _ (by dsimp [Cell.Aligned]; decide +kernel) (by decide +kernel)

theorem admissible : BabyBear.ExecutionAdmissible 5 initial 5 := by
  refine ⟨⟨rfl,fun reg => by simp [initial,RV.State.getReg],fun _ => rfl⟩,by decide,?_,by decide,by decide,?_⟩
  · intro k bound before prefixRun
    interval_cases k
    all_goals simp only [RV.runAt,step1,step2,step3,step4,Option.bind_some] at prefixRun
    all_goals obtain rfl := Option.some.inj prefixRun
    all_goals decide +kernel
  · intro k bound before prefixRun
    interval_cases k
    all_goals simp only [RV.runAt,step1,step2,step3,step4,Option.bind_some] at prefixRun
    all_goals obtain rfl := Option.some.inj prefixRun
    · exact ⟨.lui 10 0x400000,by kernel_rfl,Or.inl trivial⟩
    · exact ⟨.opImm .add 11 10 128,by kernel_rfl,Or.inl trivial⟩
    · exact ⟨.opImm .add 12 0 192,by kernel_rfl,Or.inl trivial⟩
    · exact ⟨.delegate .bigint,by kernel_rfl,Or.inr ⟨.bigint .copy true,rfl,bigint_abi⟩⟩
    · exact ⟨.inputRead 6,by kernel_rfl,Or.inl (by change (6 : RV.Reg) ≠ 0; decide)⟩

/-- The native worker changes real RAM, and the independent input is consumed
    exactly once after the call. -/
theorem final_values : after.getReg 6 = 7 ∧ RV.read after.mem 0x400000 4 = 1 ∧ after.input = [8] := by
  refine ⟨?_,?_,rfl⟩ <;> kernel_rfl

theorem satisfiable : BabyBear.ExecutionCompletenessSatisfiableClaim := by
  refine ⟨5,initial,5,after,admissible,run,by decide,rfl,3,by decide,third,fourth,0x400000,?_,?_,step4,?_⟩
  · exact run_of_execution (.snoc (.snoc (.snoc .nil step1) step2) step3)
  · kernel_rfl
  · change (0 : BitVec 32) ≠ 1
    decide +kernel

end Airbender.Trace.Construction.UnifiedMixedWitness

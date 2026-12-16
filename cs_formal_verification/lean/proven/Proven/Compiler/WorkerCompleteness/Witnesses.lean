module
public import Proven.Compiler.WorkerCompleteness.Standard
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.Proofs
open Arithmetic Trace ArchitecturalWorker
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def spec : Fin 3 → Spec
  | 0 => .bigint .copy true
  | 1 => .blakeG
  | _ => .blakeRound 0 0

def instruction (i : Fin 3) : BitVec 32 :=
  match i with
  | 0 => 0x7ca01073
  | 1 => 0x7c801073
  | _ => 0x7c701073

def before (i : Fin 3) : RV.State where
  pc := 0
  regFile reg := if reg = 10 then 0x400000 else if reg = 11 then 0x400100 else if reg = 12 then
    (if i.val = 0 then 192 else if i.val = 1 then 0 else 524288) else 0
  rom address := (instruction i).extractLsb' (8*(address.toNat%4)) 8
  mem _ := 0
  input := []

def cells (i : Fin 3) : List Cell := registerCells ++
  (List.finRange (spec i).portCount).map ((spec i).locations (before i))

theorem witness (i : Fin 3) : Example (spec i) := by
  have abi : (spec i).Admissible (cells i) (before i) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · fin_cases i
      · change Word.ofBitVec ((before 0).getReg 12) = ⟨192,0⟩; decide +kernel
      · change ((before 1).getReg 12).toNat < 256; decide +kernel
      · change Word.ofBitVec ((before 2).getReg 12) = ⟨0,8⟩; decide +kernel
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> decide +kernel
    · intro j
      exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  have aligned : ∀ cell ∈ cells i, cell.Aligned := by
    have checked : (cells i).all (fun cell => match cell with
      | .register _ => true
      | .ram address => decide (address.toNat%4 = 0)) = true := by fin_cases i <;> kernel_rfl
    intro cell member
    have entry := List.all_eq_true.mp checked cell member
    cases cell with
    | register reg => trivial
    | ram address => change address.toNat%4 = 0; exact of_decide_eq_true entry
  have registers : ∀ reg, Cell.register reg ∈ cells i := by
    intro reg
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨reg.toNat,List.mem_range.mpr reg.isLt,by simp⟩
  have fetched : RV.decode (RV.read (before i).rom (before i).pc 4) = some (.delegate (spec i).kind) := by
    fin_cases i <;> kernel_rfl
  have succeeds : (RV.stepAt RV.ROM_END (before i)).isSome = true := by
    fin_cases i <;> kernel_rfl
  cases run : RV.stepAt RV.ROM_END (before i) with
  | none => simp only [run,Option.isSome_none] at succeeds; cases succeeds
  | some after =>
    let premises : Inputs (spec i) (cells i) (before i) after 4 (fun _ => 0) :=
      ⟨abi,aligned,registers,(by intro _; decide),(by decide),(by decide),fetched,run⟩
    exact ⟨cells i,before i,after,premises,complete (spec i) _ _ _ 4 (fun _ => 0) premises⟩

end Airbender.Compiler.WorkerCompleteness.Proofs

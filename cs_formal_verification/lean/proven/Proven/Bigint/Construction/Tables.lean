module
public import Human.Circuits.Bigint.Tables.Setup
public import Human.Helpers.Core.BabyBearPrime
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

/-- The low-byte relation uses its actual fixed setup index. -/
theorem byte_member (a : Nat) (bound : a < 65536) :
    setupTable.Contains #[] #v[(a : F), ((a % 256 : Nat) : F), 41] := by
  let index : Fin 1390592 := ⟨1325056 + a, by omega⟩
  have row : setupRow index = (a,a % 256,41) := by
    dsimp only [setupRow, index]
    rw [ite_eq_right (by omega : ¬1325056 + a < 262144),
      ite_eq_right (by omega : ¬1325056 + a < 1310720),
      ite_eq_right (by omega : ¬1325056 + a < 1312768),
      ite_eq_right (by omega : ¬1325056 + a < 1316864),
      ite_eq_right (by omega : ¬1325056 + a < 1325056), Nat.add_sub_cancel_left]
  change ∃ i : Fin 1390592, _ = #v[((setupRow i).1 : F), ((setupRow i).2.1 : F), ((setupRow i).2.2 : F)]
  exact ⟨index, by rw [row]; norm_num⟩

theorem pair22_member (a b : Nat) (smallA : a < 512) (smallB : b < 512) :
    setupTable.Contains #[] #v[(a : F), (b : F), 22] := by
  let index : Fin 1390592 := ⟨512*a+b, by omega⟩
  have row : setupRow index = (a,b,22) := by
    dsimp only [setupRow, index]
    rw [ite_eq_left (by omega : 512*a+b < 262144)]
    have div : (512*a+b)/512 = a := by omega
    have mod : (512*a+b)%512 = b := by omega
    rw [div, mod]
  change ∃ i : Fin 1390592, _ = #v[((setupRow i).1 : F), ((setupRow i).2.1 : F), ((setupRow i).2.2 : F)]
  exact ⟨index, by rw [row]; norm_num⟩

theorem pair23_member (a b : Nat) (smallA : a < 1024) (smallB : b < 1024) :
    setupTable.Contains #[] #v[(a : F), (b : F), 23] := by
  let index : Fin 1390592 := ⟨262144+1024*a+b, by omega⟩
  have row : setupRow index = (a,b,23) := by
    dsimp only [setupRow, index]
    rw [ite_eq_right (by omega : ¬262144+1024*a+b < 262144),
      ite_eq_left (by omega : 262144+1024*a+b < 1310720)]
    have offset : 262144+1024*a+b-262144 = 1024*a+b := by omega
    rw [offset]
    have div : (1024*a+b)/1024 = a := by omega
    have mod : (1024*a+b)%1024 = b := by omega
    rw [div, mod]
  change ∃ i : Fin 1390592, _ = #v[((setupRow i).1 : F), ((setupRow i).2.1 : F), ((setupRow i).2.2 : F)]
  exact ⟨index, by rw [row]; norm_num⟩

def singleOffset (kind : Fin 3) : Nat := ![1310720,1312768,1316864] kind

theorem single_member (kind : Fin 3) (a : Nat) (bound : a < 2 ^ (11 + kind.val)) :
    setupTable.Contains #[] #v[(a : F), 0, ((24 + kind.val : Nat) : F)] := by
  let index : Fin 1390592 := ⟨singleOffset kind + a, by fin_cases kind <;> norm_num [singleOffset] at * <;> omega⟩
  have row : setupRow index = (a,0,24+kind.val) := by
    fin_cases kind
    all_goals norm_num at bound
    all_goals dsimp only [setupRow, index, singleOffset, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    all_goals split_ifs <;> simp_all <;> omega
  change ∃ i : Fin 1390592, _ = #v[((setupRow i).1 : F), ((setupRow i).2.1 : F), ((setupRow i).2.2 : F)]
  exact ⟨index, by rw [row]; norm_num⟩

end Airbender.Bigint.Construction

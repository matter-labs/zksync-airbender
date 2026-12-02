module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Ranges

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def timeCodes (s : Modular.FrameConstruction.Parameters) : Vector Nat 8 :=
  #v[(s.time+4)%524288,(s.time+4)/524288,
    Construction.Clock.lowDifference (s.previous 0) (s.time+0),Construction.Clock.highDifference (s.previous 0) (s.time+0),
    Construction.Clock.lowDifference (s.previous 1) (s.time+1),Construction.Clock.highDifference (s.previous 1) (s.time+1),
    Construction.Clock.lowDifference (s.previous 2) (s.time+2),Construction.Clock.highDifference (s.previous 2) (s.time+2)]

theorem comparison_fields (s : Modular.FrameConstruction.Parameters) (port : Fin 3)
    (aligned : s.time%4 = 0) (earlier : s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288) :
    (s.frame.previous port).1-s.frame.clock.1+524288*s.frame.borrows port-(port.val : F) =
      (Construction.Clock.lowDifference (s.previous port) (s.time+port.val) : F) ∧
    (s.frame.previous port).2-s.frame.clock.2-s.frame.borrows port+524288 =
      (Construction.Clock.highDifference (s.previous port) (s.time+port.val) : F) := by
  have offset := port.isLt
  have fields := Construction.Clock.comparison_equations (p := babyBearModulus) (s.previous port) (s.time+port.val)
    earlier (by omega)
  have clock := Construction.Clock.access_no_carry s.time port.val aligned (by omega)
  rw [clock.1,clock.2] at fields
  push_cast at fields
  change (((s.previous port%524288 : Nat) : F)-((s.time%524288 : Nat) : F)+
      524288*(Construction.Clock.borrow (s.previous port) (s.time+port.val) : F)-(port.val : F) = _) ∧
    (((s.previous port/524288 : Nat) : F)-((s.time/524288 : Nat) : F)-
      (Construction.Clock.borrow (s.previous port) (s.time+port.val) : F)+524288 = _)
  constructor
  · linear_combination fields.1
  · linear_combination fields.2

theorem time_values (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (aligned : s.time%4 = 0) (earlier : ∀ port, s.previous port < s.time+port.val)
    (fits : s.time+4 < 524288*524288) :
    timeValues (assignment mode s args output) = (timeCodes s).map (fun n : Nat => (n : F)) := by
  apply Vector.ext
  intro i hi
  interval_cases i
  all_goals simp only [Vector.getElem_map]
  · rfl
  · rfl
  · change (s.frame.previous 0).1-s.frame.clock.1+524288*s.frame.borrows 0 =
      (Construction.Clock.lowDifference (s.previous 0) (s.time+0) : F)
    simpa only [Fin.val_zero,Nat.cast_zero,sub_zero] using (comparison_fields s 0 aligned (earlier 0) fits).1
  · exact (comparison_fields s 0 aligned (earlier 0) fits).2
  · exact (comparison_fields s 1 aligned (earlier 1) fits).1
  · exact (comparison_fields s 1 aligned (earlier 1) fits).2
  · exact (comparison_fields s 2 aligned (earlier 2) fits).1
  · exact (comparison_fields s 2 aligned (earlier 2) fits).2

theorem time_codes_bounds (s : Modular.FrameConstruction.Parameters)
    (earlier : ∀ port, s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288) :
    ∀ i : Fin 8, (timeCodes s)[i.val] < 524288 := by
  have first := Construction.Clock.comparison_bounds (s.previous 0) (s.time+0) (earlier 0) (by omega)
  have second := Construction.Clock.comparison_bounds (s.previous 1) (s.time+1) (earlier 1) (by omega)
  have third := Construction.Clock.comparison_bounds (s.previous 2) (s.time+2) (earlier 2) (by omega)
  intro i
  fin_cases i
  · change (s.time+4)%524288 < 524288
    exact Nat.mod_lt _ (by decide)
  · change (s.time+4)/524288 < 524288
    omega
  · exact first.1
  · exact first.2
  · exact second.1
  · exact second.2
  · exact third.1
  · exact third.2

theorem time_bounds (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (aligned : s.time%4 = 0) (earlier : ∀ port, s.previous port < s.time+port.val)
    (fits : s.time+4 < 524288*524288) :
    ∀ i : Fin 8, ((timeValues (assignment mode s args output))[i.val]).val < 524288 := by
  rw [time_values mode s args output aligned earlier fits]
  intro i
  rw [Vector.getElem_map]
  exact cast_u19 _ (time_codes_bounds s earlier fits i)

end Airbender.Compiler.CPUCompleteness.SubwordMemory

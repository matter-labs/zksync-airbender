module
public import Proven.Trace.Construction.FieldProgram
public import Proven.Trace.Construction.CellUpdate
public import Proven.ISA.RV.Same

@[expose] public section
namespace Airbender.Trace.Construction.FieldSpecial
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Refresh suppression changes no architectural register value. -/
theorem register_update_same (before : RV.State) (rd : RV.Reg) (value : BitVec 32) :
    RV.Same (before.setReg rd value) (CellUpdate.update before (.register rd) value) := by
  unfold CellUpdate.update
  split
  · rename_i retained
    have same : before.getReg rd = value := Option.some.inj retained
    refine ⟨rfl,?_,rfl,rfl,rfl⟩
    intro reg
    by_cases readZero : reg = 0#5
    · subst reg
      rfl
    · change (if reg = 0#5 then 0#32 else if reg = rd then value else before.regFile reg) =
        (if reg = 0#5 then 0#32 else before.regFile reg)
      rw [ite_eq_right readZero,ite_eq_right readZero]
      by_cases equal : reg = rd
      · rw [ite_eq_left equal]
        rw [← equal] at same
        change (if reg = 0#5 then 0#32 else before.regFile reg) = value at same
        rw [ite_eq_right readZero] at same
        exact same.symm
      · exact ite_eq_right equal
  · exact RV.Same.refl _

/-- Changing the two control fields preserves agreement of register and RAM state. -/
theorem controls_same {left right : RV.State} (same : RV.Same left right) (pc : BitVec 32)
    (stream : List (BitVec 32)) :
    RV.Same {left with pc := pc,input := stream} {right with pc := pc,input := stream} :=
  ⟨rfl,same.2.1,same.2.2.1,same.2.2.2.1,rfl⟩

end Airbender.Trace.Construction.FieldSpecial

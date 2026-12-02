module
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Equations
public import Human.Circuits.UnifiedReduced.Tables.Proth120

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Bytes
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def tableFor (profile : Profile) (rom : Nat → BitVec 32) : Table (ZMod profile.modulus) (fields 10) :=
  match profile with | .babyBear => Setup.tableWith rom | .proth120 => Proth120.tableWith rom

/-- Every fixed setup row is present in either host's ROM-extended public table. -/
theorem fixed_member (profile : Profile) (rom : Nat → BitVec 32) (i : Fin 1048961) :
    (tableFor profile rom).Contains #[] ((Setup.fixedRow i).map (fun n : Nat => (n : ZMod profile.modulus))) := by
  cases profile
  · refine ⟨(⟨i.val, lt_trans i.isLt (by decide)⟩ : Fin 2097537), ?_⟩
    simp only [Setup.rowWith, i.isLt, ↓reduceDIte]
  · refine ⟨(⟨i.val, lt_trans i.isLt (by decide)⟩ : Fin 1180033), ?_⟩
    simp only [Setup.rowWith, i.isLt, ↓reduceDIte]

end Airbender.UnifiedReduced.Standard.Construction.Bytes

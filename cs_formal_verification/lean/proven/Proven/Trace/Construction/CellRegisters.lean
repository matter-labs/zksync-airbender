module
public import Proven.Trace.Construction.CellRow
public import Proven.Trace.Construction.RegisterRow

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem register_columns {p : Nat} (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32) :
    ∀ i ∈ CellView.columns,
      (CellTokens.view image time (regs 0) (.register (regs 1)) (.register (regs 2)) value).bank (p := p) i =
        (RegisterTokens.view image time regs value).bank i := by
  intro i member
  have checked : CellView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [CellView.columns, RegisterView.columns, RegisterView.rawColumns] at member
  all_goals first
    | rfl
    | norm_num [CellTokens.view, RegisterTokens.view, CellView.View.bank, RegisterView.View.bank,
        CellView.space, CellView.low, CellView.high]

/-- Retain all existing register constructors while extending the tracked domain
    to include arbitrary RAM cells. -/
noncomputable def ofRegister {cells before image time} (cert : RegisterRow.Certificate before image time)
    (covered : ∀ r, Cell.register r ∈ cells) : Certificate cells before image time where
  first := cert.regs 0
  second := .register (cert.regs 1)
  third := .register (cert.regs 2)
  inside := by intro i; fin_cases i <;> exact covered _
  value := cert.value
  target := cert.target
  assignment := cert.assignment
  zero := by intro h; exact cert.zero (Cell.register.inj h)
  active := cert.active
  columns := by
    intro i member
    exact (cert.columns i member).trans (register_columns image time cert.regs cert.value i member).symm
  start := cert.start
  finish := cert.finish
  response := by
    intro read
    rw [cert.read] at read
    cases read
  native := ordinary_native cert.read cert.native

theorem register_consistent (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (consistent : CellUpdate.Consistent cells before image) (covered : ∀ r, Cell.register r ∈ cells) :
    ∀ r, (image (.register r)).2 = before.getReg r := by
  intro r
  exact (Option.some.inj (consistent (.register r) (covered r))).symm

end Airbender.Trace.Construction.CellRow

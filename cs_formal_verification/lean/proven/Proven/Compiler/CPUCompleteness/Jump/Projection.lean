module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Equations
public import Human.Circuits.JumpBranchSlt.Artifact
public import Proven.Constraints
public import Human.Compiler.NativeArithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

inductive Mode where
  | jal | jalr | slt | branch
  deriving DecidableEq

def Mode.selector : Mode → Nat
  | .jal => 21 | .jalr => 22 | .slt => 23 | .branch => 24

def indices : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 48, 49, 50, 51, 46, 47, 74, 75, 64, 52, 53, 54, 55, 57, 58, 60, 59, 79, 56, 0, 0, 123, 124, 125, 134, 135, 136]

def symbol (mode : Mode) (i : Nat) : Airbender.Expression F :=
  if i = 4 then .const 1 else
  if 21 ≤ i ∧ i < 25 then .const (if i = mode.selector then 1 else 0) else
  if i = 25 ∧ mode = .slt then .const 0 else
  if i = 25 ∧ mode = .branch then .const 1 else
  if mode = .branch ∧ (i = 50 ∨ i = 51) then .const 0 else
  if (11 ≤ i ∧ i < 21) ∨ (26 ≤ i ∧ i < 30) then .const 0 else .var ⟨i⟩

/-- The raw link/comparison result precedes the native write suppression. -/
def targetSymbol (mode : Mode) (i : Nat) : Airbender.Expression F :=
  if i = 47 then .add (.mul (symbol mode 23) (symbol mode 59))
    (.mul (.add (symbol mode 21) (symbol mode 22)) (symbol mode 74)) else
  if i = 48 then .mul (.add (symbol mode 21) (symbol mode 22)) (symbol mode 75) else
  symbol mode ((indices[i]?).getD 0)

def project (mode : Mode) (logical : Nat → F) (i : Nat) : F :=
  (targetSymbol mode i).eval (Verification.environment logical)

/-- Internal constructor evidence, derived from architectural instruction data. -/
def Compatible (mode : Mode) (logical : Nat → F) : Prop :=
  ∀ i, (symbol mode i).eval (Verification.environment logical) = logical i

def source : List (Airbender.Expression F) := UnifiedReduced.Modular.FrameConstruction.equations .babyBear

def targets : List (Airbender.Expression F) :=
  FlatOperation.constraints (Airbender.JumpBranchSlt.importedConstraints (p := babyBearModulus))

def relations (mode : Mode) : List (Polynomial 137 F) :=
  source.map (fun e => CleanExpression.polynomial (Fin.ofNat 137)
    (UnifiedReduced.Modular.FrameConstruction.substitute (symbol mode) e))

end Airbender.Compiler.CPUCompleteness.Jump

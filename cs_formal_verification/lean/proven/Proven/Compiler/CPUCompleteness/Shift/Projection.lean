module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Equations
public import Human.Circuits.ShiftBinop.Artifact
public import Proven.Constraints
public import Human.Compiler.NativeArithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

inductive Mode where
  | shift | xor | or | and
  deriving DecidableEq

def Mode.wideTag : Mode → Nat | .shift => 0 | .xor => 52 | .or => 53 | .and => 54
def Mode.nativeTag : Mode → Nat | .shift => 0 | .xor => 4 | .or => 6 | .and => 7

def indices : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 26, 27, 30, 31, 32, 33, 34, 35, 74, 0, 75, 0, 40, 41, 76, 0, 77, 0, 48, 49, 50, 51, 46, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 83, 84, 85, 82, 87, 88, 89, 90, 91, 92, 93, 94, 86, 96, 97, 98, 99, 100, 101, 102, 103, 95, 105, 106, 107, 108, 109, 110, 111, 112, 104, 114, 115, 116, 117, 118, 119, 120, 121, 113, 123, 124, 125, 134, 135, 136]

def symbol (mode : Mode) (i : Nat) : Airbender.Expression F :=
  if i = 4 then .const 1 else
  if i = 26 then .const (if mode = .shift then 1 else 0) else
  if i = 27 then .const (if mode = .shift then 0 else 1) else
  if (11 ≤ i ∧ i < 26) ∨ (28 ≤ i ∧ i < 30) ∨ i = 81 then .const 0 else
  if mode ≠ .shift ∧ i ∈ [10,86,95,104,113] then .const mode.wideTag else
  if mode ≠ .shift ∧ i ∈ [59,60,61,63,64,65,67,68,69,71,72,73] then .const 0 else .var ⟨i⟩

def targetSymbol (mode : Mode) (i : Nat) : Airbender.Expression F :=
  if i = 19 then symbol mode 74 else
  if i = 20 then .mul (.const (-7864320)) (.add (symbol mode 36) (.mul (.const (-1)) (symbol mode 74))) else
  if i = 21 then symbol mode 75 else
  if i = 22 then .mul (.const (-7864320)) (.add (symbol mode 37) (.mul (.const (-1)) (symbol mode 75))) else
  if i = 25 then symbol mode 76 else
  if i = 26 then .mul (.const (-7864320)) (.add (symbol mode 42) (.mul (.const (-1)) (symbol mode 76))) else
  if i = 27 then symbol mode 77 else
  if i = 28 then .mul (.const (-7864320)) (.add (symbol mode 43) (.mul (.const (-1)) (symbol mode 77))) else
  if mode ≠ .shift ∧ i ∈ [10,64,73,82,91] then .const mode.nativeTag else
  if mode ≠ .shift ∧ 36 ≤ i ∧ i < 52 then
    if i < 40 then symbol mode (58+4*(i-36)) else .const 0 else
  symbol mode ((indices[i]?).getD 0)

def project (mode : Mode) (logical : Nat → F) (i : Nat) : F :=
  (targetSymbol mode i).eval (Verification.environment logical)

def Compatible (mode : Mode) (logical : Nat → F) : Prop :=
  ∀ i, (symbol mode i).eval (Verification.environment logical) = logical i

def source : List (Airbender.Expression F) := UnifiedReduced.Modular.FrameConstruction.equations .babyBear

def targets : List (Airbender.Expression F) :=
  FlatOperation.constraints (Airbender.ShiftBinop.importedConstraints (p := babyBearModulus))

def relations (mode : Mode) : List (Polynomial 137 F) :=
  source.map (fun e => CleanExpression.polynomial (Fin.ofNat 137)
    (UnifiedReduced.Modular.FrameConstruction.substitute (symbol mode) e))

end Airbender.Compiler.CPUCompleteness.Shift

module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Equations
public import Human.Circuits.WordMemory.Artifact
public import Human.Helpers.Memory.ROM
public import Proven.Constraints
public import Human.Compiler.NativeArithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic UnifiedReduced.Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def indices : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 80, 54, 0, 83, 84, 84, 85, 85, 4, 82, 123, 124, 125, 134, 135, 136]

def symbol (i : Nat) : Airbender.Expression F :=
  if i = 4 then .const 1 else if 10 ≤ i ∧ i < 28 then .const 0 else
  if i = 28 then .add (.const 1) (.mul (.const (-1)) (.var ⟨29⟩)) else .var ⟨i⟩

/-- Select the actual RAM address from the distinct load and store ports. -/
def targetSymbol (i : Nat) : Airbender.Expression F :=
  if i = 38 then .add
    (.mul (symbol 28) (.add (symbol 38) (.mul (.const 65536) (symbol 39))))
    (.mul (symbol 29) (.add (symbol 44) (.mul (.const 65536) (symbol 45))))
  else symbol ((indices[i]?).getD 0)

def project (logical : Nat → F) (i : Nat) : F := (targetSymbol i).eval (Verification.environment logical)

def source : List (Airbender.Expression F) := equations .babyBear

def targets : List (Airbender.Expression F) := FlatOperation.constraints (Airbender.WordMemory.importedConstraints (p := babyBearModulus) (Trace.ROM.table [] []))

def relations : List (Polynomial 137 F) := source.map (fun e =>
  CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute symbol e))

def combination0 : Combination relations := []

theorem checked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[0]'(by change 0 < 27; decide))))
    (combination relations combination0) = true := by kernel_rfl

def combination1 : Combination relations := [((constant (1 : F)),⟨28,by change 28 < 120; decide⟩), ((constant (1 : F)),⟨26,by change 26 < 120; decide⟩)]

theorem checked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[1]'(by change 1 < 27; decide))))
    (combination relations combination1) = true := by kernel_rfl

def combination2 : Combination relations := [((constant (1 : F)),⟨29,by change 29 < 120; decide⟩), ((constant (1 : F)),⟨27,by change 27 < 120; decide⟩)]

theorem checked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[2]'(by change 2 < 27; decide))))
    (combination relations combination2) = true := by kernel_rfl

def combination3 : Combination relations := [((constant (30720 : F)),⟨30,by change 30 < 120; decide⟩)]

theorem checked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[3]'(by change 3 < 27; decide))))
    (combination relations combination3) = true := by kernel_rfl

def combination4 : Combination relations := [((constant (1069547521 : F)),⟨30,by change 30 < 120; decide⟩), ((constant (30720 : F)),⟨31,by change 31 < 120; decide⟩)]

theorem checked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[4]'(by change 4 < 27; decide))))
    (combination relations combination4) = true := by kernel_rfl

def combination5 : Combination relations := [((constant (2013265920 : F)),⟨110,by change 110 < 120; decide⟩)]

theorem checked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[5]'(by change 5 < 27; decide))))
    (combination relations combination5) = true := by kernel_rfl

def combination6 : Combination relations := [((constant (2013265920 : F)),⟨111,by change 111 < 120; decide⟩)]

theorem checked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[6]'(by change 6 < 27; decide))))
    (combination relations combination6) = true := by kernel_rfl

def combination7 : Combination relations := [((constant (1 : F)),⟨36,by change 36 < 120; decide⟩), ((constant (1 : F)),⟨35,by change 35 < 120; decide⟩), ((constant (1 : F)),⟨34,by change 34 < 120; decide⟩)]

theorem checked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[7]'(by change 7 < 27; decide))))
    (combination relations combination7) = true := by kernel_rfl

def combination8 : Combination relations := [((constant (1 : F)),⟨37,by change 37 < 120; decide⟩)]

theorem checked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[8]'(by change 8 < 27; decide))))
    (combination relations combination8) = true := by kernel_rfl

def combination9 : Combination relations := []

theorem checked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[9]'(by change 9 < 27; decide))))
    (combination relations combination9) = true := by kernel_rfl

def combination10 : Combination relations := []

theorem checked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[10]'(by change 10 < 27; decide))))
    (combination relations combination10) = true := by kernel_rfl

def combination11 : Combination relations := [((constant (1 : F)),⟨46,by change 46 < 120; decide⟩), ((add (multiply (constant (1 : F)) (atom ⟨57,by decide⟩)) (multiply (constant (65536 : F)) (atom ⟨58,by decide⟩))),⟨39,by change 39 < 120; decide⟩), ((add (multiply (constant (2013265920 : F)) (atom ⟨57,by decide⟩)) (multiply (constant (2013200385 : F)) (atom ⟨58,by decide⟩))),⟨37,by change 37 < 120; decide⟩), ((multiply (constant (1 : F)) (atom ⟨54,by decide⟩)),⟨32,by change 32 < 120; decide⟩), ((multiply (constant (1 : F)) (atom ⟨54,by decide⟩)),⟨33,by change 33 < 120; decide⟩), ((multiply (constant (65536 : F)) (atom ⟨54,by decide⟩)),⟨34,by change 34 < 120; decide⟩), ((multiply (constant (65536 : F)) (atom ⟨54,by decide⟩)),⟨35,by change 35 < 120; decide⟩)]

theorem checked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[11]'(by change 11 < 27; decide))))
    (combination relations combination11) = true := by kernel_rfl

def combination12 : Combination relations := [((constant (1 : F)),⟨47,by change 47 < 120; decide⟩), ((constant (2013265920 : F)),⟨40,by change 40 < 120; decide⟩), ((multiply (constant (1 : F)) (atom ⟨42,by decide⟩)),⟨39,by change 39 < 120; decide⟩), ((multiply (constant (2013265920 : F)) (atom ⟨42,by decide⟩)),⟨37,by change 37 < 120; decide⟩)]

theorem checked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[12]'(by change 12 < 27; decide))))
    (combination relations combination12) = true := by kernel_rfl

def combination13 : Combination relations := []

theorem checked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[13]'(by change 13 < 27; decide))))
    (combination relations combination13) = true := by kernel_rfl

def combination14 : Combination relations := [((constant (1 : F)),⟨48,by change 48 < 120; decide⟩), ((constant (2013265920 : F)),⟨41,by change 41 < 120; decide⟩), ((multiply (constant (1 : F)) (atom ⟨43,by decide⟩)),⟨39,by change 39 < 120; decide⟩), ((multiply (constant (2013265920 : F)) (atom ⟨43,by decide⟩)),⟨37,by change 37 < 120; decide⟩)]

theorem checked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[14]'(by change 14 < 27; decide))))
    (combination relations combination14) = true := by kernel_rfl

def combination15 : Combination relations := []

theorem checked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[15]'(by change 15 < 27; decide))))
    (combination relations combination15) = true := by kernel_rfl

def combination16 : Combination relations := []

theorem checked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[16]'(by change 16 < 27; decide))))
    (combination relations combination16) = true := by kernel_rfl

def combination17 : Combination relations := [((constant (1 : F)),⟨45,by change 45 < 120; decide⟩), ((constant (34 : F)),⟨39,by change 39 < 120; decide⟩), ((constant (2013265887 : F)),⟨37,by change 37 < 120; decide⟩)]

theorem checked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[17]'(by change 17 < 27; decide))))
    (combination relations combination17) = true := by kernel_rfl

def combination18 : Combination relations := [((constant (1 : F)),⟨116,by change 116 < 120; decide⟩), ((add (add (add (constant (1761638399 : F)) (multiply (constant (943718400 : F)) (atom ⟨0,by decide⟩))) (multiply (constant (1069547521 : F)) (atom ⟨30,by decide⟩))) (multiply (constant (2013235201 : F)) (atom ⟨122,by decide⟩))),⟨85,by change 85 < 120; decide⟩)]

theorem checked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[18]'(by change 18 < 27; decide))))
    (combination relations combination18) = true := by kernel_rfl

def combination19 : Combination relations := [((constant (1 : F)),⟨86,by change 86 < 120; decide⟩), ((constant (2013235201 : F)),⟨85,by change 85 < 120; decide⟩)]

theorem checked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[19]'(by change 19 < 27; decide))))
    (combination relations combination19) = true := by kernel_rfl

def combination20 : Combination relations := [((constant (1 : F)),⟨89,by change 89 < 120; decide⟩)]

theorem checked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[20]'(by change 20 < 27; decide))))
    (combination relations combination20) = true := by kernel_rfl

def combination21 : Combination relations := [((constant (1 : F)),⟨90,by change 90 < 120; decide⟩)]

theorem checked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[21]'(by change 21 < 27; decide))))
    (combination relations combination21) = true := by kernel_rfl

def combination22 : Combination relations := [((constant (1 : F)),⟨108,by change 108 < 120; decide⟩)]

theorem checked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[22]'(by change 22 < 27; decide))))
    (combination relations combination22) = true := by kernel_rfl

def combination23 : Combination relations := [((constant (1 : F)),⟨112,by change 112 < 120; decide⟩)]

theorem checked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[23]'(by change 23 < 27; decide))))
    (combination relations combination23) = true := by kernel_rfl

def combination24 : Combination relations := [((constant (1 : F)),⟨117,by change 117 < 120; decide⟩)]

theorem checked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[24]'(by change 24 < 27; decide))))
    (combination relations combination24) = true := by kernel_rfl

def combination25 : Combination relations := [((constant (1 : F)),⟨118,by change 118 < 120; decide⟩)]

theorem checked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[25]'(by change 25 < 27; decide))))
    (combination relations combination25) = true := by kernel_rfl

def combination26 : Combination relations := [((constant (1 : F)),⟨119,by change 119 < 120; decide⟩)]

theorem checked26 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[26]'(by change 26 < 27; decide))))
    (combination relations combination26) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.WordMemory

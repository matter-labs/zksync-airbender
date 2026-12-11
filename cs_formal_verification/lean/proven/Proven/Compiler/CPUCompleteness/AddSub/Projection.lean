module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Equations
public import Human.Circuits.AddSub.Artifact
public import Proven.Constraints
public import Human.Compiler.NativeArithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic UnifiedReduced.Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The variable map is checked through the actual imported target expressions. -/
def indices : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 48, 49, 50, 51, 46, 47, 74, 75, 53, 52, 78, 123, 124, 125, 134, 135, 136]

def symbol (i : Nat) : Airbender.Expression F :=
  if i = 4 then .const 1 else if 20 ≤ i ∧ i < 30 then .const 0 else .var ⟨i⟩

def targetSymbol (i : Nat) : Airbender.Expression F := symbol ((indices[i]?).getD 0)

def project (logical : Nat → F) (i : Nat) : F := (targetSymbol i).eval (Verification.environment logical)

def source : List (Airbender.Expression F) := equations .babyBear

def targets : List (Airbender.Expression F) := FlatOperation.constraints (Airbender.AddSub.importedConstraints (p := babyBearModulus))

def relations : List (Polynomial 137 F) :=
  source.map (fun e => CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute symbol e))

def combination0 : Combination relations := []

theorem checked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[0]'(by change 0 < 30; decide))))
    (combination relations combination0) = true := by kernel_rfl

def combination1 : Combination relations := [(constant (1 : F),⟨1,by change 1 < 120; decide⟩)]

theorem checked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[1]'(by change 1 < 30; decide))))
    (combination relations combination1) = true := by kernel_rfl

def combination2 : Combination relations := [(constant (1 : F),⟨2,by change 2 < 120; decide⟩)]

theorem checked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[2]'(by change 2 < 30; decide))))
    (combination relations combination2) = true := by kernel_rfl

def combination3 : Combination relations := [(constant (1 : F),⟨3,by change 3 < 120; decide⟩)]

theorem checked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[3]'(by change 3 < 30; decide))))
    (combination relations combination3) = true := by kernel_rfl

def combination4 : Combination relations := [(constant (1 : F),⟨4,by change 4 < 120; decide⟩)]

theorem checked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[4]'(by change 4 < 30; decide))))
    (combination relations combination4) = true := by kernel_rfl

def combination5 : Combination relations := [(constant (1 : F),⟨5,by change 5 < 120; decide⟩)]

theorem checked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[5]'(by change 5 < 30; decide))))
    (combination relations combination5) = true := by kernel_rfl

def combination6 : Combination relations := [(constant (1 : F),⟨6,by change 6 < 120; decide⟩)]

theorem checked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[6]'(by change 6 < 30; decide))))
    (combination relations combination6) = true := by kernel_rfl

def combination7 : Combination relations := [(constant (1 : F),⟨7,by change 7 < 120; decide⟩)]

theorem checked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[7]'(by change 7 < 30; decide))))
    (combination relations combination7) = true := by kernel_rfl

def combination8 : Combination relations := [(constant (1 : F),⟨8,by change 8 < 120; decide⟩)]

theorem checked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[8]'(by change 8 < 30; decide))))
    (combination relations combination8) = true := by kernel_rfl

def combination9 : Combination relations := [(constant (1 : F),⟨9,by change 9 < 120; decide⟩)]

theorem checked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[9]'(by change 9 < 30; decide))))
    (combination relations combination9) = true := by kernel_rfl

def combination10 : Combination relations := [(constant (1 : F),⟨10,by change 10 < 120; decide⟩)]

theorem checked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[10]'(by change 10 < 30; decide))))
    (combination relations combination10) = true := by kernel_rfl

def combination11 : Combination relations := [(constant (1 : F),⟨11,by change 11 < 120; decide⟩)]

theorem checked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[11]'(by change 11 < 30; decide))))
    (combination relations combination11) = true := by kernel_rfl

def combination12 : Combination relations := [(multiply (constant (2013235201 : F)) (atom ⟨122,by decide⟩),⟨85,by change 85 < 120; decide⟩), (constant (1 : F),⟨116,by change 116 < 120; decide⟩), (constant (1761638399 : F),⟨85,by change 85 < 120; decide⟩), (multiply (constant (1069547521 : F)) (atom ⟨30,by decide⟩),⟨85,by change 85 < 120; decide⟩), (multiply (constant (943718400 : F)) (atom ⟨0,by decide⟩),⟨85,by change 85 < 120; decide⟩)]

theorem checked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[12]'(by change 12 < 30; decide))))
    (combination relations combination12) = true := by kernel_rfl

def combination13 : Combination relations := [(constant (1 : F),⟨86,by change 86 < 120; decide⟩), (constant (2013235201 : F),⟨85,by change 85 < 120; decide⟩)]

theorem checked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[13]'(by change 13 < 30; decide))))
    (combination relations combination13) = true := by kernel_rfl

def combination14 : Combination relations := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem checked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[14]'(by change 14 < 30; decide))))
    (combination relations combination14) = true := by kernel_rfl

def combination15 : Combination relations := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem checked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[15]'(by change 15 < 30; decide))))
    (combination relations combination15) = true := by kernel_rfl

def combination16 : Combination relations := [(constant (1 : F),⟨91,by change 91 < 120; decide⟩)]

theorem checked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[16]'(by change 16 < 30; decide))))
    (combination relations combination16) = true := by kernel_rfl

def combination17 : Combination relations := [(constant (1 : F),⟨92,by change 92 < 120; decide⟩)]

theorem checked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[17]'(by change 17 < 30; decide))))
    (combination relations combination17) = true := by kernel_rfl

def combination18 : Combination relations := [(constant (1 : F),⟨93,by change 93 < 120; decide⟩)]

theorem checked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[18]'(by change 18 < 30; decide))))
    (combination relations combination18) = true := by kernel_rfl

def combination19 : Combination relations := [(constant (1 : F),⟨94,by change 94 < 120; decide⟩)]

theorem checked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[19]'(by change 19 < 30; decide))))
    (combination relations combination19) = true := by kernel_rfl

def combination20 : Combination relations := [(constant (1 : F),⟨95,by change 95 < 120; decide⟩)]

theorem checked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[20]'(by change 20 < 30; decide))))
    (combination relations combination20) = true := by kernel_rfl

def combination21 : Combination relations := [(constant (1 : F),⟨96,by change 96 < 120; decide⟩)]

theorem checked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[21]'(by change 21 < 30; decide))))
    (combination relations combination21) = true := by kernel_rfl

def combination22 : Combination relations := [(constant (1 : F),⟨97,by change 97 < 120; decide⟩)]

theorem checked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[22]'(by change 22 < 30; decide))))
    (combination relations combination22) = true := by kernel_rfl

def combination23 : Combination relations := [(constant (1 : F),⟨98,by change 98 < 120; decide⟩)]

theorem checked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[23]'(by change 23 < 30; decide))))
    (combination relations combination23) = true := by kernel_rfl

def combination24 : Combination relations := [(constant (1 : F),⟨99,by change 99 < 120; decide⟩)]

theorem checked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[24]'(by change 24 < 30; decide))))
    (combination relations combination24) = true := by kernel_rfl

def combination25 : Combination relations := [(constant (1 : F),⟨111,by change 111 < 120; decide⟩)]

theorem checked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[25]'(by change 25 < 30; decide))))
    (combination relations combination25) = true := by kernel_rfl

def combination26 : Combination relations := [(constant (1 : F),⟨110,by change 110 < 120; decide⟩)]

theorem checked26 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[26]'(by change 26 < 30; decide))))
    (combination relations combination26) = true := by kernel_rfl

def combination27 : Combination relations := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem checked27 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[27]'(by change 27 < 30; decide))))
    (combination relations combination27) = true := by kernel_rfl

def combination28 : Combination relations := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem checked28 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[28]'(by change 28 < 30; decide))))
    (combination relations combination28) = true := by kernel_rfl

def combination29 : Combination relations := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem checked29 : equal
    (CleanExpression.polynomial (Fin.ofNat 137) (UnifiedReduced.Modular.FrameConstruction.substitute targetSymbol (targets[29]'(by change 29 < 30; decide))))
    (combination relations combination29) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.AddSub

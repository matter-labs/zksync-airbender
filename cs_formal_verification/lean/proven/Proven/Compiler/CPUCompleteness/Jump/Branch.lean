module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Jump.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def branchCombination0 : Combination (relations .branch) := []

theorem branchChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[0]'(by change 0 < 26; decide))))
    (combination (relations .branch) branchCombination0) = true := by kernel_rfl

def branchCombination1 : Combination (relations .branch) := [(constant (1 : F),⟨12,by change 12 < 120; decide⟩)]

theorem branchChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[1]'(by change 1 < 26; decide))))
    (combination (relations .branch) branchCombination1) = true := by kernel_rfl

def branchCombination2 : Combination (relations .branch) := [(constant (1 : F),⟨13,by change 13 < 120; decide⟩)]

theorem branchChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[2]'(by change 2 < 26; decide))))
    (combination (relations .branch) branchCombination2) = true := by kernel_rfl

def branchCombination3 : Combination (relations .branch) := [(constant (1 : F),⟨14,by change 14 < 120; decide⟩)]

theorem branchChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[3]'(by change 3 < 26; decide))))
    (combination (relations .branch) branchCombination3) = true := by kernel_rfl

def branchCombination4 : Combination (relations .branch) := [(constant (1 : F),⟨15,by change 15 < 120; decide⟩)]

theorem branchChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[4]'(by change 4 < 26; decide))))
    (combination (relations .branch) branchCombination4) = true := by kernel_rfl

def branchCombination5 : Combination (relations .branch) := [(constant (1 : F),⟨16,by change 16 < 120; decide⟩)]

theorem branchChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[5]'(by change 5 < 26; decide))))
    (combination (relations .branch) branchCombination5) = true := by kernel_rfl

def branchCombination6 : Combination (relations .branch) := [(constant (1 : F),⟨17,by change 17 < 120; decide⟩)]

theorem branchChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[6]'(by change 6 < 26; decide))))
    (combination (relations .branch) branchCombination6) = true := by kernel_rfl

def branchCombination7 : Combination (relations .branch) := [(constant (1 : F),⟨18,by change 18 < 120; decide⟩)]

theorem branchChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[7]'(by change 7 < 26; decide))))
    (combination (relations .branch) branchCombination7) = true := by kernel_rfl

def branchCombination8 : Combination (relations .branch) := []

theorem branchChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[8]'(by change 8 < 26; decide))))
    (combination (relations .branch) branchCombination8) = true := by kernel_rfl

def branchCombination9 : Combination (relations .branch) := []

theorem branchChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[9]'(by change 9 < 26; decide))))
    (combination (relations .branch) branchCombination9) = true := by kernel_rfl

def branchCombination10 : Combination (relations .branch) := []

theorem branchChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[10]'(by change 10 < 26; decide))))
    (combination (relations .branch) branchCombination10) = true := by kernel_rfl

def branchCombination11 : Combination (relations .branch) := []

theorem branchChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[11]'(by change 11 < 26; decide))))
    (combination (relations .branch) branchCombination11) = true := by kernel_rfl

def branchCombination12 : Combination (relations .branch) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem branchChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[12]'(by change 12 < 26; decide))))
    (combination (relations .branch) branchCombination12) = true := by kernel_rfl

def branchCombination13 : Combination (relations .branch) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem branchChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[13]'(by change 13 < 26; decide))))
    (combination (relations .branch) branchCombination13) = true := by kernel_rfl

def branchCombination14 : Combination (relations .branch) := []

theorem branchChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[14]'(by change 14 < 26; decide))))
    (combination (relations .branch) branchCombination14) = true := by kernel_rfl

def branchCombination15 : Combination (relations .branch) := []

theorem branchChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[15]'(by change 15 < 26; decide))))
    (combination (relations .branch) branchCombination15) = true := by kernel_rfl

def branchCombination16 : Combination (relations .branch) := []

theorem branchChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[16]'(by change 16 < 26; decide))))
    (combination (relations .branch) branchCombination16) = true := by kernel_rfl

def branchCombination17 : Combination (relations .branch) := []

theorem branchChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[17]'(by change 17 < 26; decide))))
    (combination (relations .branch) branchCombination17) = true := by kernel_rfl

def branchCombination18 : Combination (relations .branch) := []

theorem branchChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[18]'(by change 18 < 26; decide))))
    (combination (relations .branch) branchCombination18) = true := by kernel_rfl

def branchCombination19 : Combination (relations .branch) := [(constant (1 : F),⟨110,by change 110 < 120; decide⟩)]

theorem branchChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[19]'(by change 19 < 26; decide))))
    (combination (relations .branch) branchCombination19) = true := by kernel_rfl

def branchCombination20 : Combination (relations .branch) := [(constant (1 : F),⟨111,by change 111 < 120; decide⟩)]

theorem branchChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[20]'(by change 20 < 26; decide))))
    (combination (relations .branch) branchCombination20) = true := by kernel_rfl

def branchCombination21 : Combination (relations .branch) := [(constant (1 : F),⟨112,by change 112 < 120; decide⟩)]

theorem branchChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[21]'(by change 21 < 26; decide))))
    (combination (relations .branch) branchCombination21) = true := by kernel_rfl

def branchCombination22 : Combination (relations .branch) := [(constant (1 : F),⟨113,by change 113 < 120; decide⟩)]

theorem branchChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[22]'(by change 22 < 26; decide))))
    (combination (relations .branch) branchCombination22) = true := by kernel_rfl

def branchCombination23 : Combination (relations .branch) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem branchChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[23]'(by change 23 < 26; decide))))
    (combination (relations .branch) branchCombination23) = true := by kernel_rfl

def branchCombination24 : Combination (relations .branch) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem branchChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[24]'(by change 24 < 26; decide))))
    (combination (relations .branch) branchCombination24) = true := by kernel_rfl

def branchCombination25 : Combination (relations .branch) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem branchChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .branch) (targets[25]'(by change 25 < 26; decide))))
    (combination (relations .branch) branchCombination25) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Jump

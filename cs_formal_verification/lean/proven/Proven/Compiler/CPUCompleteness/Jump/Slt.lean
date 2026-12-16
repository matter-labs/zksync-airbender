module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Jump.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def sltCombination0 : Combination (relations .slt) := []

theorem sltChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[0]'(by change 0 < 26; decide))))
    (combination (relations .slt) sltCombination0) = true := by kernel_rfl

def sltCombination1 : Combination (relations .slt) := [(constant (1 : F),⟨12,by change 12 < 120; decide⟩)]

theorem sltChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[1]'(by change 1 < 26; decide))))
    (combination (relations .slt) sltCombination1) = true := by kernel_rfl

def sltCombination2 : Combination (relations .slt) := [(constant (1 : F),⟨13,by change 13 < 120; decide⟩)]

theorem sltChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[2]'(by change 2 < 26; decide))))
    (combination (relations .slt) sltCombination2) = true := by kernel_rfl

def sltCombination3 : Combination (relations .slt) := [(constant (1 : F),⟨14,by change 14 < 120; decide⟩)]

theorem sltChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[3]'(by change 3 < 26; decide))))
    (combination (relations .slt) sltCombination3) = true := by kernel_rfl

def sltCombination4 : Combination (relations .slt) := [(constant (1 : F),⟨15,by change 15 < 120; decide⟩)]

theorem sltChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[4]'(by change 4 < 26; decide))))
    (combination (relations .slt) sltCombination4) = true := by kernel_rfl

def sltCombination5 : Combination (relations .slt) := [(constant (1 : F),⟨16,by change 16 < 120; decide⟩)]

theorem sltChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[5]'(by change 5 < 26; decide))))
    (combination (relations .slt) sltCombination5) = true := by kernel_rfl

def sltCombination6 : Combination (relations .slt) := [(constant (1 : F),⟨17,by change 17 < 120; decide⟩)]

theorem sltChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[6]'(by change 6 < 26; decide))))
    (combination (relations .slt) sltCombination6) = true := by kernel_rfl

def sltCombination7 : Combination (relations .slt) := [(constant (1 : F),⟨18,by change 18 < 120; decide⟩)]

theorem sltChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[7]'(by change 7 < 26; decide))))
    (combination (relations .slt) sltCombination7) = true := by kernel_rfl

def sltCombination8 : Combination (relations .slt) := []

theorem sltChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[8]'(by change 8 < 26; decide))))
    (combination (relations .slt) sltCombination8) = true := by kernel_rfl

def sltCombination9 : Combination (relations .slt) := []

theorem sltChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[9]'(by change 9 < 26; decide))))
    (combination (relations .slt) sltCombination9) = true := by kernel_rfl

def sltCombination10 : Combination (relations .slt) := [(constant (1 : F),⟨19,by change 19 < 120; decide⟩)]

theorem sltChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[10]'(by change 10 < 26; decide))))
    (combination (relations .slt) sltCombination10) = true := by kernel_rfl

def sltCombination11 : Combination (relations .slt) := [(constant (2013265920 : F),⟨21,by change 21 < 120; decide⟩)]

theorem sltChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[11]'(by change 11 < 26; decide))))
    (combination (relations .slt) sltCombination11) = true := by kernel_rfl

def sltCombination12 : Combination (relations .slt) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem sltChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[12]'(by change 12 < 26; decide))))
    (combination (relations .slt) sltCombination12) = true := by kernel_rfl

def sltCombination13 : Combination (relations .slt) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem sltChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[13]'(by change 13 < 26; decide))))
    (combination (relations .slt) sltCombination13) = true := by kernel_rfl

def sltCombination14 : Combination (relations .slt) := []

theorem sltChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[14]'(by change 14 < 26; decide))))
    (combination (relations .slt) sltCombination14) = true := by kernel_rfl

def sltCombination15 : Combination (relations .slt) := []

theorem sltChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[15]'(by change 15 < 26; decide))))
    (combination (relations .slt) sltCombination15) = true := by kernel_rfl

def sltCombination16 : Combination (relations .slt) := []

theorem sltChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[16]'(by change 16 < 26; decide))))
    (combination (relations .slt) sltCombination16) = true := by kernel_rfl

def sltCombination17 : Combination (relations .slt) := []

theorem sltChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[17]'(by change 17 < 26; decide))))
    (combination (relations .slt) sltCombination17) = true := by kernel_rfl

def sltCombination18 : Combination (relations .slt) := []

theorem sltChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[18]'(by change 18 < 26; decide))))
    (combination (relations .slt) sltCombination18) = true := by kernel_rfl

def sltCombination19 : Combination (relations .slt) := [(constant (1 : F),⟨110,by change 110 < 120; decide⟩)]

theorem sltChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[19]'(by change 19 < 26; decide))))
    (combination (relations .slt) sltCombination19) = true := by kernel_rfl

def sltCombination20 : Combination (relations .slt) := [(constant (1 : F),⟨111,by change 111 < 120; decide⟩)]

theorem sltChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[20]'(by change 20 < 26; decide))))
    (combination (relations .slt) sltCombination20) = true := by kernel_rfl

def sltCombination21 : Combination (relations .slt) := [(constant (1 : F),⟨112,by change 112 < 120; decide⟩)]

theorem sltChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[21]'(by change 21 < 26; decide))))
    (combination (relations .slt) sltCombination21) = true := by kernel_rfl

def sltCombination22 : Combination (relations .slt) := [(constant (1 : F),⟨113,by change 113 < 120; decide⟩)]

theorem sltChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[22]'(by change 22 < 26; decide))))
    (combination (relations .slt) sltCombination22) = true := by kernel_rfl

def sltCombination23 : Combination (relations .slt) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem sltChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[23]'(by change 23 < 26; decide))))
    (combination (relations .slt) sltCombination23) = true := by kernel_rfl

def sltCombination24 : Combination (relations .slt) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem sltChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[24]'(by change 24 < 26; decide))))
    (combination (relations .slt) sltCombination24) = true := by kernel_rfl

def sltCombination25 : Combination (relations .slt) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem sltChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .slt) (targets[25]'(by change 25 < 26; decide))))
    (combination (relations .slt) sltCombination25) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Jump

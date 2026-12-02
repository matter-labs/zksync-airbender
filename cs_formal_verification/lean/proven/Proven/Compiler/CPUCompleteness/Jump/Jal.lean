module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Jump.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def jalCombination0 : Combination (relations .jal) := []

theorem jalChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[0]'(by change 0 < 26; decide))))
    (combination (relations .jal) jalCombination0) = true := by kernel_rfl

def jalCombination1 : Combination (relations .jal) := [(constant (1 : F),⟨12,by change 12 < 120; decide⟩)]

theorem jalChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[1]'(by change 1 < 26; decide))))
    (combination (relations .jal) jalCombination1) = true := by kernel_rfl

def jalCombination2 : Combination (relations .jal) := [(constant (1 : F),⟨13,by change 13 < 120; decide⟩)]

theorem jalChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[2]'(by change 2 < 26; decide))))
    (combination (relations .jal) jalCombination2) = true := by kernel_rfl

def jalCombination3 : Combination (relations .jal) := [(constant (1 : F),⟨14,by change 14 < 120; decide⟩)]

theorem jalChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[3]'(by change 3 < 26; decide))))
    (combination (relations .jal) jalCombination3) = true := by kernel_rfl

def jalCombination4 : Combination (relations .jal) := [(constant (1 : F),⟨15,by change 15 < 120; decide⟩)]

theorem jalChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[4]'(by change 4 < 26; decide))))
    (combination (relations .jal) jalCombination4) = true := by kernel_rfl

def jalCombination5 : Combination (relations .jal) := [(constant (1 : F),⟨16,by change 16 < 120; decide⟩)]

theorem jalChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[5]'(by change 5 < 26; decide))))
    (combination (relations .jal) jalCombination5) = true := by kernel_rfl

def jalCombination6 : Combination (relations .jal) := [(constant (1 : F),⟨17,by change 17 < 120; decide⟩)]

theorem jalChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[6]'(by change 6 < 26; decide))))
    (combination (relations .jal) jalCombination6) = true := by kernel_rfl

def jalCombination7 : Combination (relations .jal) := [(constant (1 : F),⟨18,by change 18 < 120; decide⟩)]

theorem jalChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[7]'(by change 7 < 26; decide))))
    (combination (relations .jal) jalCombination7) = true := by kernel_rfl

def jalCombination8 : Combination (relations .jal) := []

theorem jalChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[8]'(by change 8 < 26; decide))))
    (combination (relations .jal) jalCombination8) = true := by kernel_rfl

def jalCombination9 : Combination (relations .jal) := []

theorem jalChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[9]'(by change 9 < 26; decide))))
    (combination (relations .jal) jalCombination9) = true := by kernel_rfl

def jalCombination10 : Combination (relations .jal) := [(constant (1 : F),⟨19,by change 19 < 120; decide⟩), (constant (2013265920 : F),⟨22,by change 22 < 120; decide⟩)]

theorem jalChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[10]'(by change 10 < 26; decide))))
    (combination (relations .jal) jalCombination10) = true := by kernel_rfl

def jalCombination11 : Combination (relations .jal) := [(constant (1 : F),⟨20,by change 20 < 120; decide⟩), (constant (2013265920 : F),⟨23,by change 23 < 120; decide⟩)]

theorem jalChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[11]'(by change 11 < 26; decide))))
    (combination (relations .jal) jalCombination11) = true := by kernel_rfl

def jalCombination12 : Combination (relations .jal) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem jalChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[12]'(by change 12 < 26; decide))))
    (combination (relations .jal) jalCombination12) = true := by kernel_rfl

def jalCombination13 : Combination (relations .jal) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem jalChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[13]'(by change 13 < 26; decide))))
    (combination (relations .jal) jalCombination13) = true := by kernel_rfl

def jalCombination14 : Combination (relations .jal) := []

theorem jalChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[14]'(by change 14 < 26; decide))))
    (combination (relations .jal) jalCombination14) = true := by kernel_rfl

def jalCombination15 : Combination (relations .jal) := []

theorem jalChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[15]'(by change 15 < 26; decide))))
    (combination (relations .jal) jalCombination15) = true := by kernel_rfl

def jalCombination16 : Combination (relations .jal) := []

theorem jalChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[16]'(by change 16 < 26; decide))))
    (combination (relations .jal) jalCombination16) = true := by kernel_rfl

def jalCombination17 : Combination (relations .jal) := []

theorem jalChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[17]'(by change 17 < 26; decide))))
    (combination (relations .jal) jalCombination17) = true := by kernel_rfl

def jalCombination18 : Combination (relations .jal) := [(constant (1 : F),⟨105,by change 105 < 120; decide⟩)]

theorem jalChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[18]'(by change 18 < 26; decide))))
    (combination (relations .jal) jalCombination18) = true := by kernel_rfl

def jalCombination19 : Combination (relations .jal) := [(constant (1 : F),⟨110,by change 110 < 120; decide⟩)]

theorem jalChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[19]'(by change 19 < 26; decide))))
    (combination (relations .jal) jalCombination19) = true := by kernel_rfl

def jalCombination20 : Combination (relations .jal) := [(constant (1 : F),⟨111,by change 111 < 120; decide⟩)]

theorem jalChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[20]'(by change 20 < 26; decide))))
    (combination (relations .jal) jalCombination20) = true := by kernel_rfl

def jalCombination21 : Combination (relations .jal) := [(constant (1 : F),⟨112,by change 112 < 120; decide⟩)]

theorem jalChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[21]'(by change 21 < 26; decide))))
    (combination (relations .jal) jalCombination21) = true := by kernel_rfl

def jalCombination22 : Combination (relations .jal) := [(constant (1 : F),⟨113,by change 113 < 120; decide⟩)]

theorem jalChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[22]'(by change 22 < 26; decide))))
    (combination (relations .jal) jalCombination22) = true := by kernel_rfl

def jalCombination23 : Combination (relations .jal) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem jalChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[23]'(by change 23 < 26; decide))))
    (combination (relations .jal) jalCombination23) = true := by kernel_rfl

def jalCombination24 : Combination (relations .jal) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem jalChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[24]'(by change 24 < 26; decide))))
    (combination (relations .jal) jalCombination24) = true := by kernel_rfl

def jalCombination25 : Combination (relations .jal) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem jalChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jal) (targets[25]'(by change 25 < 26; decide))))
    (combination (relations .jal) jalCombination25) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Jump

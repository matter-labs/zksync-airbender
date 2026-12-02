module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Jump.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def jalrCombination0 : Combination (relations .jalr) := []

theorem jalrChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[0]'(by change 0 < 26; decide))))
    (combination (relations .jalr) jalrCombination0) = true := by kernel_rfl

def jalrCombination1 : Combination (relations .jalr) := [(constant (1 : F),⟨12,by change 12 < 120; decide⟩)]

theorem jalrChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[1]'(by change 1 < 26; decide))))
    (combination (relations .jalr) jalrCombination1) = true := by kernel_rfl

def jalrCombination2 : Combination (relations .jalr) := [(constant (1 : F),⟨13,by change 13 < 120; decide⟩)]

theorem jalrChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[2]'(by change 2 < 26; decide))))
    (combination (relations .jalr) jalrCombination2) = true := by kernel_rfl

def jalrCombination3 : Combination (relations .jalr) := [(constant (1 : F),⟨14,by change 14 < 120; decide⟩)]

theorem jalrChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[3]'(by change 3 < 26; decide))))
    (combination (relations .jalr) jalrCombination3) = true := by kernel_rfl

def jalrCombination4 : Combination (relations .jalr) := [(constant (1 : F),⟨15,by change 15 < 120; decide⟩)]

theorem jalrChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[4]'(by change 4 < 26; decide))))
    (combination (relations .jalr) jalrCombination4) = true := by kernel_rfl

def jalrCombination5 : Combination (relations .jalr) := [(constant (1 : F),⟨16,by change 16 < 120; decide⟩)]

theorem jalrChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[5]'(by change 5 < 26; decide))))
    (combination (relations .jalr) jalrCombination5) = true := by kernel_rfl

def jalrCombination6 : Combination (relations .jalr) := [(constant (1 : F),⟨17,by change 17 < 120; decide⟩)]

theorem jalrChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[6]'(by change 6 < 26; decide))))
    (combination (relations .jalr) jalrCombination6) = true := by kernel_rfl

def jalrCombination7 : Combination (relations .jalr) := [(constant (1 : F),⟨18,by change 18 < 120; decide⟩)]

theorem jalrChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[7]'(by change 7 < 26; decide))))
    (combination (relations .jalr) jalrCombination7) = true := by kernel_rfl

def jalrCombination8 : Combination (relations .jalr) := []

theorem jalrChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[8]'(by change 8 < 26; decide))))
    (combination (relations .jalr) jalrCombination8) = true := by kernel_rfl

def jalrCombination9 : Combination (relations .jalr) := []

theorem jalrChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[9]'(by change 9 < 26; decide))))
    (combination (relations .jalr) jalrCombination9) = true := by kernel_rfl

def jalrCombination10 : Combination (relations .jalr) := [(constant (1 : F),⟨19,by change 19 < 120; decide⟩), (constant (2013265920 : F),⟨22,by change 22 < 120; decide⟩)]

theorem jalrChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[10]'(by change 10 < 26; decide))))
    (combination (relations .jalr) jalrCombination10) = true := by kernel_rfl

def jalrCombination11 : Combination (relations .jalr) := [(constant (1 : F),⟨20,by change 20 < 120; decide⟩), (constant (2013265920 : F),⟨23,by change 23 < 120; decide⟩)]

theorem jalrChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[11]'(by change 11 < 26; decide))))
    (combination (relations .jalr) jalrCombination11) = true := by kernel_rfl

def jalrCombination12 : Combination (relations .jalr) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem jalrChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[12]'(by change 12 < 26; decide))))
    (combination (relations .jalr) jalrCombination12) = true := by kernel_rfl

def jalrCombination13 : Combination (relations .jalr) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem jalrChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[13]'(by change 13 < 26; decide))))
    (combination (relations .jalr) jalrCombination13) = true := by kernel_rfl

def jalrCombination14 : Combination (relations .jalr) := []

theorem jalrChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[14]'(by change 14 < 26; decide))))
    (combination (relations .jalr) jalrCombination14) = true := by kernel_rfl

def jalrCombination15 : Combination (relations .jalr) := []

theorem jalrChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[15]'(by change 15 < 26; decide))))
    (combination (relations .jalr) jalrCombination15) = true := by kernel_rfl

def jalrCombination16 : Combination (relations .jalr) := []

theorem jalrChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[16]'(by change 16 < 26; decide))))
    (combination (relations .jalr) jalrCombination16) = true := by kernel_rfl

def jalrCombination17 : Combination (relations .jalr) := []

theorem jalrChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[17]'(by change 17 < 26; decide))))
    (combination (relations .jalr) jalrCombination17) = true := by kernel_rfl

def jalrCombination18 : Combination (relations .jalr) := [(constant (1 : F),⟨105,by change 105 < 120; decide⟩)]

theorem jalrChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[18]'(by change 18 < 26; decide))))
    (combination (relations .jalr) jalrCombination18) = true := by kernel_rfl

def jalrCombination19 : Combination (relations .jalr) := [(constant (1 : F),⟨110,by change 110 < 120; decide⟩)]

theorem jalrChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[19]'(by change 19 < 26; decide))))
    (combination (relations .jalr) jalrCombination19) = true := by kernel_rfl

def jalrCombination20 : Combination (relations .jalr) := [(constant (1 : F),⟨111,by change 111 < 120; decide⟩)]

theorem jalrChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[20]'(by change 20 < 26; decide))))
    (combination (relations .jalr) jalrCombination20) = true := by kernel_rfl

def jalrCombination21 : Combination (relations .jalr) := [(constant (1 : F),⟨112,by change 112 < 120; decide⟩)]

theorem jalrChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[21]'(by change 21 < 26; decide))))
    (combination (relations .jalr) jalrCombination21) = true := by kernel_rfl

def jalrCombination22 : Combination (relations .jalr) := [(constant (1 : F),⟨113,by change 113 < 120; decide⟩)]

theorem jalrChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[22]'(by change 22 < 26; decide))))
    (combination (relations .jalr) jalrCombination22) = true := by kernel_rfl

def jalrCombination23 : Combination (relations .jalr) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem jalrChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[23]'(by change 23 < 26; decide))))
    (combination (relations .jalr) jalrCombination23) = true := by kernel_rfl

def jalrCombination24 : Combination (relations .jalr) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem jalrChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[24]'(by change 24 < 26; decide))))
    (combination (relations .jalr) jalrCombination24) = true := by kernel_rfl

def jalrCombination25 : Combination (relations .jalr) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem jalrChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .jalr) (targets[25]'(by change 25 < 26; decide))))
    (combination (relations .jalr) jalrCombination25) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Jump

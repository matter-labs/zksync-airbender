module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Shift.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def shiftCombination0 : Combination (relations .shift) := []

theorem shiftChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[0]'(by change 0 < 52; decide))))
    (combination (relations .shift) shiftCombination0) = true := by kernel_rfl

def shiftCombination1 : Combination (relations .shift) := [(constant (1 : F),⟨46,by change 46 < 120; decide⟩)]

theorem shiftChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[1]'(by change 1 < 52; decide))))
    (combination (relations .shift) shiftCombination1) = true := by kernel_rfl

def shiftCombination2 : Combination (relations .shift) := [(constant (1 : F),⟨47,by change 47 < 120; decide⟩)]

theorem shiftChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[2]'(by change 2 < 52; decide))))
    (combination (relations .shift) shiftCombination2) = true := by kernel_rfl

def shiftCombination3 : Combination (relations .shift) := [(constant (1 : F),⟨48,by change 48 < 120; decide⟩)]

theorem shiftChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[3]'(by change 3 < 52; decide))))
    (combination (relations .shift) shiftCombination3) = true := by kernel_rfl

def shiftCombination4 : Combination (relations .shift) := [(constant (1 : F),⟨45,by change 45 < 120; decide⟩)]

theorem shiftChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[4]'(by change 4 < 52; decide))))
    (combination (relations .shift) shiftCombination4) = true := by kernel_rfl

def shiftCombination5 : Combination (relations .shift) := [(constant (1 : F),⟨50,by change 50 < 120; decide⟩)]

theorem shiftChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[5]'(by change 5 < 52; decide))))
    (combination (relations .shift) shiftCombination5) = true := by kernel_rfl

def shiftCombination6 : Combination (relations .shift) := [(constant (1 : F),⟨51,by change 51 < 120; decide⟩)]

theorem shiftChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[6]'(by change 6 < 52; decide))))
    (combination (relations .shift) shiftCombination6) = true := by kernel_rfl

def shiftCombination7 : Combination (relations .shift) := [(constant (1 : F),⟨52,by change 52 < 120; decide⟩)]

theorem shiftChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[7]'(by change 7 < 52; decide))))
    (combination (relations .shift) shiftCombination7) = true := by kernel_rfl

def shiftCombination8 : Combination (relations .shift) := [(constant (1 : F),⟨53,by change 53 < 120; decide⟩)]

theorem shiftChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[8]'(by change 8 < 52; decide))))
    (combination (relations .shift) shiftCombination8) = true := by kernel_rfl

def shiftCombination9 : Combination (relations .shift) := [(constant (1 : F),⟨54,by change 54 < 120; decide⟩)]

theorem shiftChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[9]'(by change 9 < 52; decide))))
    (combination (relations .shift) shiftCombination9) = true := by kernel_rfl

def shiftCombination10 : Combination (relations .shift) := [(constant (1 : F),⟨55,by change 55 < 120; decide⟩)]

theorem shiftChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[10]'(by change 10 < 52; decide))))
    (combination (relations .shift) shiftCombination10) = true := by kernel_rfl

def shiftCombination11 : Combination (relations .shift) := [(constant (1 : F),⟨56,by change 56 < 120; decide⟩)]

theorem shiftChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[11]'(by change 11 < 52; decide))))
    (combination (relations .shift) shiftCombination11) = true := by kernel_rfl

def shiftCombination12 : Combination (relations .shift) := [(constant (1 : F),⟨57,by change 57 < 120; decide⟩)]

theorem shiftChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[12]'(by change 12 < 52; decide))))
    (combination (relations .shift) shiftCombination12) = true := by kernel_rfl

def shiftCombination13 : Combination (relations .shift) := [(constant (1 : F),⟨49,by change 49 < 120; decide⟩)]

theorem shiftChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[13]'(by change 13 < 52; decide))))
    (combination (relations .shift) shiftCombination13) = true := by kernel_rfl

def shiftCombination14 : Combination (relations .shift) := [(constant (1 : F),⟨59,by change 59 < 120; decide⟩)]

theorem shiftChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[14]'(by change 14 < 52; decide))))
    (combination (relations .shift) shiftCombination14) = true := by kernel_rfl

def shiftCombination15 : Combination (relations .shift) := [(constant (1 : F),⟨60,by change 60 < 120; decide⟩)]

theorem shiftChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[15]'(by change 15 < 52; decide))))
    (combination (relations .shift) shiftCombination15) = true := by kernel_rfl

def shiftCombination16 : Combination (relations .shift) := [(constant (1 : F),⟨61,by change 61 < 120; decide⟩)]

theorem shiftChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[16]'(by change 16 < 52; decide))))
    (combination (relations .shift) shiftCombination16) = true := by kernel_rfl

def shiftCombination17 : Combination (relations .shift) := [(constant (1 : F),⟨62,by change 62 < 120; decide⟩)]

theorem shiftChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[17]'(by change 17 < 52; decide))))
    (combination (relations .shift) shiftCombination17) = true := by kernel_rfl

def shiftCombination18 : Combination (relations .shift) := [(constant (1 : F),⟨63,by change 63 < 120; decide⟩)]

theorem shiftChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[18]'(by change 18 < 52; decide))))
    (combination (relations .shift) shiftCombination18) = true := by kernel_rfl

def shiftCombination19 : Combination (relations .shift) := [(constant (1 : F),⟨64,by change 64 < 120; decide⟩)]

theorem shiftChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[19]'(by change 19 < 52; decide))))
    (combination (relations .shift) shiftCombination19) = true := by kernel_rfl

def shiftCombination20 : Combination (relations .shift) := [(constant (1 : F),⟨65,by change 65 < 120; decide⟩)]

theorem shiftChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[20]'(by change 20 < 52; decide))))
    (combination (relations .shift) shiftCombination20) = true := by kernel_rfl

def shiftCombination21 : Combination (relations .shift) := [(constant (1 : F),⟨66,by change 66 < 120; decide⟩)]

theorem shiftChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[21]'(by change 21 < 52; decide))))
    (combination (relations .shift) shiftCombination21) = true := by kernel_rfl

def shiftCombination22 : Combination (relations .shift) := [(constant (1 : F),⟨58,by change 58 < 120; decide⟩)]

theorem shiftChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[22]'(by change 22 < 52; decide))))
    (combination (relations .shift) shiftCombination22) = true := by kernel_rfl

def shiftCombination23 : Combination (relations .shift) := [(constant (1 : F),⟨68,by change 68 < 120; decide⟩)]

theorem shiftChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[23]'(by change 23 < 52; decide))))
    (combination (relations .shift) shiftCombination23) = true := by kernel_rfl

def shiftCombination24 : Combination (relations .shift) := [(constant (1 : F),⟨69,by change 69 < 120; decide⟩)]

theorem shiftChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[24]'(by change 24 < 52; decide))))
    (combination (relations .shift) shiftCombination24) = true := by kernel_rfl

def shiftCombination25 : Combination (relations .shift) := [(constant (1 : F),⟨70,by change 70 < 120; decide⟩)]

theorem shiftChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[25]'(by change 25 < 52; decide))))
    (combination (relations .shift) shiftCombination25) = true := by kernel_rfl

def shiftCombination26 : Combination (relations .shift) := [(constant (1 : F),⟨71,by change 71 < 120; decide⟩)]

theorem shiftChecked26 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[26]'(by change 26 < 52; decide))))
    (combination (relations .shift) shiftCombination26) = true := by kernel_rfl

def shiftCombination27 : Combination (relations .shift) := [(constant (1 : F),⟨72,by change 72 < 120; decide⟩)]

theorem shiftChecked27 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[27]'(by change 27 < 52; decide))))
    (combination (relations .shift) shiftCombination27) = true := by kernel_rfl

def shiftCombination28 : Combination (relations .shift) := [(constant (1 : F),⟨73,by change 73 < 120; decide⟩)]

theorem shiftChecked28 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[28]'(by change 28 < 52; decide))))
    (combination (relations .shift) shiftCombination28) = true := by kernel_rfl

def shiftCombination29 : Combination (relations .shift) := [(constant (1 : F),⟨74,by change 74 < 120; decide⟩)]

theorem shiftChecked29 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[29]'(by change 29 < 52; decide))))
    (combination (relations .shift) shiftCombination29) = true := by kernel_rfl

def shiftCombination30 : Combination (relations .shift) := [(constant (1 : F),⟨75,by change 75 < 120; decide⟩)]

theorem shiftChecked30 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[30]'(by change 30 < 52; decide))))
    (combination (relations .shift) shiftCombination30) = true := by kernel_rfl

def shiftCombination31 : Combination (relations .shift) := [(constant (1 : F),⟨67,by change 67 < 120; decide⟩)]

theorem shiftChecked31 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[31]'(by change 31 < 52; decide))))
    (combination (relations .shift) shiftCombination31) = true := by kernel_rfl

def shiftCombination32 : Combination (relations .shift) := [(constant (1 : F),⟨77,by change 77 < 120; decide⟩)]

theorem shiftChecked32 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[32]'(by change 32 < 52; decide))))
    (combination (relations .shift) shiftCombination32) = true := by kernel_rfl

def shiftCombination33 : Combination (relations .shift) := [(constant (1 : F),⟨78,by change 78 < 120; decide⟩)]

theorem shiftChecked33 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[33]'(by change 33 < 52; decide))))
    (combination (relations .shift) shiftCombination33) = true := by kernel_rfl

def shiftCombination34 : Combination (relations .shift) := [(constant (1 : F),⟨79,by change 79 < 120; decide⟩)]

theorem shiftChecked34 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[34]'(by change 34 < 52; decide))))
    (combination (relations .shift) shiftCombination34) = true := by kernel_rfl

def shiftCombination35 : Combination (relations .shift) := [(constant (1 : F),⟨80,by change 80 < 120; decide⟩)]

theorem shiftChecked35 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[35]'(by change 35 < 52; decide))))
    (combination (relations .shift) shiftCombination35) = true := by kernel_rfl

def shiftCombination36 : Combination (relations .shift) := [(constant (1 : F),⟨81,by change 81 < 120; decide⟩)]

theorem shiftChecked36 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[36]'(by change 36 < 52; decide))))
    (combination (relations .shift) shiftCombination36) = true := by kernel_rfl

def shiftCombination37 : Combination (relations .shift) := [(constant (1 : F),⟨82,by change 82 < 120; decide⟩)]

theorem shiftChecked37 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[37]'(by change 37 < 52; decide))))
    (combination (relations .shift) shiftCombination37) = true := by kernel_rfl

def shiftCombination38 : Combination (relations .shift) := [(constant (1 : F),⟨83,by change 83 < 120; decide⟩)]

theorem shiftChecked38 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[38]'(by change 38 < 52; decide))))
    (combination (relations .shift) shiftCombination38) = true := by kernel_rfl

def shiftCombination39 : Combination (relations .shift) := [(constant (1 : F),⟨84,by change 84 < 120; decide⟩)]

theorem shiftChecked39 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[39]'(by change 39 < 52; decide))))
    (combination (relations .shift) shiftCombination39) = true := by kernel_rfl

def shiftCombination40 : Combination (relations .shift) := [(constant (1 : F),⟨76,by change 76 < 120; decide⟩)]

theorem shiftChecked40 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[40]'(by change 40 < 52; decide))))
    (combination (relations .shift) shiftCombination40) = true := by kernel_rfl

def shiftCombination41 : Combination (relations .shift) := [(constant (1 : F),⟨24,by change 24 < 120; decide⟩)]

theorem shiftChecked41 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[41]'(by change 41 < 52; decide))))
    (combination (relations .shift) shiftCombination41) = true := by kernel_rfl

def shiftCombination42 : Combination (relations .shift) := [(constant (1 : F),⟨25,by change 25 < 120; decide⟩)]

theorem shiftChecked42 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[42]'(by change 42 < 52; decide))))
    (combination (relations .shift) shiftCombination42) = true := by kernel_rfl

def shiftCombination43 : Combination (relations .shift) := [(multiply (constant (2013235201 : F)) (atom ⟨122,by decide⟩),⟨85,by change 85 < 120; decide⟩), (constant (1 : F),⟨116,by change 116 < 120; decide⟩), (constant (1761638399 : F),⟨85,by change 85 < 120; decide⟩), (multiply (constant (1069547521 : F)) (atom ⟨30,by decide⟩),⟨85,by change 85 < 120; decide⟩), (multiply (constant (943718400 : F)) (atom ⟨0,by decide⟩),⟨85,by change 85 < 120; decide⟩)]

theorem shiftChecked43 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[43]'(by change 43 < 52; decide))))
    (combination (relations .shift) shiftCombination43) = true := by kernel_rfl

def shiftCombination44 : Combination (relations .shift) := [(constant (1 : F),⟨86,by change 86 < 120; decide⟩), (constant (2013235201 : F),⟨85,by change 85 < 120; decide⟩)]

theorem shiftChecked44 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[44]'(by change 44 < 52; decide))))
    (combination (relations .shift) shiftCombination44) = true := by kernel_rfl

def shiftCombination45 : Combination (relations .shift) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem shiftChecked45 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[45]'(by change 45 < 52; decide))))
    (combination (relations .shift) shiftCombination45) = true := by kernel_rfl

def shiftCombination46 : Combination (relations .shift) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem shiftChecked46 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[46]'(by change 46 < 52; decide))))
    (combination (relations .shift) shiftCombination46) = true := by kernel_rfl

def shiftCombination47 : Combination (relations .shift) := []

theorem shiftChecked47 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[47]'(by change 47 < 52; decide))))
    (combination (relations .shift) shiftCombination47) = true := by kernel_rfl

def shiftCombination48 : Combination (relations .shift) := []

theorem shiftChecked48 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[48]'(by change 48 < 52; decide))))
    (combination (relations .shift) shiftCombination48) = true := by kernel_rfl

def shiftCombination49 : Combination (relations .shift) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem shiftChecked49 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[49]'(by change 49 < 52; decide))))
    (combination (relations .shift) shiftCombination49) = true := by kernel_rfl

def shiftCombination50 : Combination (relations .shift) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem shiftChecked50 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[50]'(by change 50 < 52; decide))))
    (combination (relations .shift) shiftCombination50) = true := by kernel_rfl

def shiftCombination51 : Combination (relations .shift) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem shiftChecked51 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .shift) (targets[51]'(by change 51 < 52; decide))))
    (combination (relations .shift) shiftCombination51) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Shift

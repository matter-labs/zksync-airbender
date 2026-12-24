module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Shift.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def orCombination0 : Combination (relations .or) := []

theorem orChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[0]'(by change 0 < 52; decide))))
    (combination (relations .or) orCombination0) = true := by kernel_rfl

def orCombination1 : Combination (relations .or) := [(constant (1 : F),⟨46,by change 46 < 120; decide⟩)]

theorem orChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[1]'(by change 1 < 52; decide))))
    (combination (relations .or) orCombination1) = true := by kernel_rfl

def orCombination2 : Combination (relations .or) := [(constant (1 : F),⟨47,by change 47 < 120; decide⟩)]

theorem orChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[2]'(by change 2 < 52; decide))))
    (combination (relations .or) orCombination2) = true := by kernel_rfl

def orCombination3 : Combination (relations .or) := [(constant (1 : F),⟨48,by change 48 < 120; decide⟩)]

theorem orChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[3]'(by change 3 < 52; decide))))
    (combination (relations .or) orCombination3) = true := by kernel_rfl

def orCombination4 : Combination (relations .or) := [(constant (1 : F),⟨45,by change 45 < 120; decide⟩)]

theorem orChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[4]'(by change 4 < 52; decide))))
    (combination (relations .or) orCombination4) = true := by kernel_rfl

def orCombination5 : Combination (relations .or) := [(constant (1 : F),⟨50,by change 50 < 120; decide⟩)]

theorem orChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[5]'(by change 5 < 52; decide))))
    (combination (relations .or) orCombination5) = true := by kernel_rfl

def orCombination6 : Combination (relations .or) := [(constant (1 : F),⟨51,by change 51 < 120; decide⟩)]

theorem orChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[6]'(by change 6 < 52; decide))))
    (combination (relations .or) orCombination6) = true := by kernel_rfl

def orCombination7 : Combination (relations .or) := [(constant (1 : F),⟨52,by change 52 < 120; decide⟩)]

theorem orChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[7]'(by change 7 < 52; decide))))
    (combination (relations .or) orCombination7) = true := by kernel_rfl

def orCombination8 : Combination (relations .or) := [(constant (1 : F),⟨53,by change 53 < 120; decide⟩)]

theorem orChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[8]'(by change 8 < 52; decide))))
    (combination (relations .or) orCombination8) = true := by kernel_rfl

def orCombination9 : Combination (relations .or) := [(constant (1 : F),⟨54,by change 54 < 120; decide⟩)]

theorem orChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[9]'(by change 9 < 52; decide))))
    (combination (relations .or) orCombination9) = true := by kernel_rfl

def orCombination10 : Combination (relations .or) := [(constant (1 : F),⟨55,by change 55 < 120; decide⟩)]

theorem orChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[10]'(by change 10 < 52; decide))))
    (combination (relations .or) orCombination10) = true := by kernel_rfl

def orCombination11 : Combination (relations .or) := [(constant (1 : F),⟨56,by change 56 < 120; decide⟩)]

theorem orChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[11]'(by change 11 < 52; decide))))
    (combination (relations .or) orCombination11) = true := by kernel_rfl

def orCombination12 : Combination (relations .or) := [(constant (1 : F),⟨57,by change 57 < 120; decide⟩)]

theorem orChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[12]'(by change 12 < 52; decide))))
    (combination (relations .or) orCombination12) = true := by kernel_rfl

def orCombination13 : Combination (relations .or) := []

theorem orChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[13]'(by change 13 < 52; decide))))
    (combination (relations .or) orCombination13) = true := by kernel_rfl

def orCombination14 : Combination (relations .or) := [(constant (1 : F),⟨59,by change 59 < 120; decide⟩)]

theorem orChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[14]'(by change 14 < 52; decide))))
    (combination (relations .or) orCombination14) = true := by kernel_rfl

def orCombination15 : Combination (relations .or) := [(constant (1 : F),⟨60,by change 60 < 120; decide⟩)]

theorem orChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[15]'(by change 15 < 52; decide))))
    (combination (relations .or) orCombination15) = true := by kernel_rfl

def orCombination16 : Combination (relations .or) := [(constant (1 : F),⟨61,by change 61 < 120; decide⟩)]

theorem orChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[16]'(by change 16 < 52; decide))))
    (combination (relations .or) orCombination16) = true := by kernel_rfl

def orCombination17 : Combination (relations .or) := [(constant (1 : F),⟨62,by change 62 < 120; decide⟩)]

theorem orChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[17]'(by change 17 < 52; decide))))
    (combination (relations .or) orCombination17) = true := by kernel_rfl

def orCombination18 : Combination (relations .or) := [(constant (1 : F),⟨63,by change 63 < 120; decide⟩)]

theorem orChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[18]'(by change 18 < 52; decide))))
    (combination (relations .or) orCombination18) = true := by kernel_rfl

def orCombination19 : Combination (relations .or) := [(constant (1 : F),⟨64,by change 64 < 120; decide⟩)]

theorem orChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[19]'(by change 19 < 52; decide))))
    (combination (relations .or) orCombination19) = true := by kernel_rfl

def orCombination20 : Combination (relations .or) := [(constant (1 : F),⟨65,by change 65 < 120; decide⟩)]

theorem orChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[20]'(by change 20 < 52; decide))))
    (combination (relations .or) orCombination20) = true := by kernel_rfl

def orCombination21 : Combination (relations .or) := [(constant (1 : F),⟨66,by change 66 < 120; decide⟩)]

theorem orChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[21]'(by change 21 < 52; decide))))
    (combination (relations .or) orCombination21) = true := by kernel_rfl

def orCombination22 : Combination (relations .or) := []

theorem orChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[22]'(by change 22 < 52; decide))))
    (combination (relations .or) orCombination22) = true := by kernel_rfl

def orCombination23 : Combination (relations .or) := [(constant (1 : F),⟨68,by change 68 < 120; decide⟩)]

theorem orChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[23]'(by change 23 < 52; decide))))
    (combination (relations .or) orCombination23) = true := by kernel_rfl

def orCombination24 : Combination (relations .or) := [(constant (1 : F),⟨69,by change 69 < 120; decide⟩)]

theorem orChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[24]'(by change 24 < 52; decide))))
    (combination (relations .or) orCombination24) = true := by kernel_rfl

def orCombination25 : Combination (relations .or) := [(constant (1 : F),⟨70,by change 70 < 120; decide⟩)]

theorem orChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[25]'(by change 25 < 52; decide))))
    (combination (relations .or) orCombination25) = true := by kernel_rfl

def orCombination26 : Combination (relations .or) := [(constant (1 : F),⟨71,by change 71 < 120; decide⟩)]

theorem orChecked26 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[26]'(by change 26 < 52; decide))))
    (combination (relations .or) orCombination26) = true := by kernel_rfl

def orCombination27 : Combination (relations .or) := [(constant (1 : F),⟨72,by change 72 < 120; decide⟩)]

theorem orChecked27 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[27]'(by change 27 < 52; decide))))
    (combination (relations .or) orCombination27) = true := by kernel_rfl

def orCombination28 : Combination (relations .or) := [(constant (1 : F),⟨73,by change 73 < 120; decide⟩)]

theorem orChecked28 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[28]'(by change 28 < 52; decide))))
    (combination (relations .or) orCombination28) = true := by kernel_rfl

def orCombination29 : Combination (relations .or) := [(constant (1 : F),⟨74,by change 74 < 120; decide⟩)]

theorem orChecked29 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[29]'(by change 29 < 52; decide))))
    (combination (relations .or) orCombination29) = true := by kernel_rfl

def orCombination30 : Combination (relations .or) := [(constant (1 : F),⟨75,by change 75 < 120; decide⟩)]

theorem orChecked30 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[30]'(by change 30 < 52; decide))))
    (combination (relations .or) orCombination30) = true := by kernel_rfl

def orCombination31 : Combination (relations .or) := []

theorem orChecked31 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[31]'(by change 31 < 52; decide))))
    (combination (relations .or) orCombination31) = true := by kernel_rfl

def orCombination32 : Combination (relations .or) := [(constant (1 : F),⟨77,by change 77 < 120; decide⟩)]

theorem orChecked32 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[32]'(by change 32 < 52; decide))))
    (combination (relations .or) orCombination32) = true := by kernel_rfl

def orCombination33 : Combination (relations .or) := [(constant (1 : F),⟨78,by change 78 < 120; decide⟩)]

theorem orChecked33 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[33]'(by change 33 < 52; decide))))
    (combination (relations .or) orCombination33) = true := by kernel_rfl

def orCombination34 : Combination (relations .or) := [(constant (1 : F),⟨79,by change 79 < 120; decide⟩)]

theorem orChecked34 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[34]'(by change 34 < 52; decide))))
    (combination (relations .or) orCombination34) = true := by kernel_rfl

def orCombination35 : Combination (relations .or) := [(constant (1 : F),⟨80,by change 80 < 120; decide⟩)]

theorem orChecked35 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[35]'(by change 35 < 52; decide))))
    (combination (relations .or) orCombination35) = true := by kernel_rfl

def orCombination36 : Combination (relations .or) := [(constant (1 : F),⟨81,by change 81 < 120; decide⟩)]

theorem orChecked36 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[36]'(by change 36 < 52; decide))))
    (combination (relations .or) orCombination36) = true := by kernel_rfl

def orCombination37 : Combination (relations .or) := [(constant (1 : F),⟨82,by change 82 < 120; decide⟩)]

theorem orChecked37 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[37]'(by change 37 < 52; decide))))
    (combination (relations .or) orCombination37) = true := by kernel_rfl

def orCombination38 : Combination (relations .or) := [(constant (1 : F),⟨83,by change 83 < 120; decide⟩)]

theorem orChecked38 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[38]'(by change 38 < 52; decide))))
    (combination (relations .or) orCombination38) = true := by kernel_rfl

def orCombination39 : Combination (relations .or) := [(constant (1 : F),⟨84,by change 84 < 120; decide⟩)]

theorem orChecked39 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[39]'(by change 39 < 52; decide))))
    (combination (relations .or) orCombination39) = true := by kernel_rfl

def orCombination40 : Combination (relations .or) := []

theorem orChecked40 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[40]'(by change 40 < 52; decide))))
    (combination (relations .or) orCombination40) = true := by kernel_rfl

def orCombination41 : Combination (relations .or) := [(constant (1 : F),⟨24,by change 24 < 120; decide⟩)]

theorem orChecked41 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[41]'(by change 41 < 52; decide))))
    (combination (relations .or) orCombination41) = true := by kernel_rfl

def orCombination42 : Combination (relations .or) := [(constant (1 : F),⟨25,by change 25 < 120; decide⟩)]

theorem orChecked42 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[42]'(by change 42 < 52; decide))))
    (combination (relations .or) orCombination42) = true := by kernel_rfl

def orCombination43 : Combination (relations .or) := [(multiply (constant (2013235201 : F)) (atom ⟨122,by decide⟩),⟨85,by change 85 < 120; decide⟩), (constant (1 : F),⟨116,by change 116 < 120; decide⟩), (constant (1761638399 : F),⟨85,by change 85 < 120; decide⟩), (multiply (constant (1069547521 : F)) (atom ⟨30,by decide⟩),⟨85,by change 85 < 120; decide⟩), (multiply (constant (943718400 : F)) (atom ⟨0,by decide⟩),⟨85,by change 85 < 120; decide⟩)]

theorem orChecked43 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[43]'(by change 43 < 52; decide))))
    (combination (relations .or) orCombination43) = true := by kernel_rfl

def orCombination44 : Combination (relations .or) := [(constant (1 : F),⟨86,by change 86 < 120; decide⟩), (constant (2013235201 : F),⟨85,by change 85 < 120; decide⟩)]

theorem orChecked44 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[44]'(by change 44 < 52; decide))))
    (combination (relations .or) orCombination44) = true := by kernel_rfl

def orCombination45 : Combination (relations .or) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem orChecked45 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[45]'(by change 45 < 52; decide))))
    (combination (relations .or) orCombination45) = true := by kernel_rfl

def orCombination46 : Combination (relations .or) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem orChecked46 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[46]'(by change 46 < 52; decide))))
    (combination (relations .or) orCombination46) = true := by kernel_rfl

def orCombination47 : Combination (relations .or) := []

theorem orChecked47 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[47]'(by change 47 < 52; decide))))
    (combination (relations .or) orCombination47) = true := by kernel_rfl

def orCombination48 : Combination (relations .or) := []

theorem orChecked48 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[48]'(by change 48 < 52; decide))))
    (combination (relations .or) orCombination48) = true := by kernel_rfl

def orCombination49 : Combination (relations .or) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem orChecked49 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[49]'(by change 49 < 52; decide))))
    (combination (relations .or) orCombination49) = true := by kernel_rfl

def orCombination50 : Combination (relations .or) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem orChecked50 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[50]'(by change 50 < 52; decide))))
    (combination (relations .or) orCombination50) = true := by kernel_rfl

def orCombination51 : Combination (relations .or) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem orChecked51 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .or) (targets[51]'(by change 51 < 52; decide))))
    (combination (relations .or) orCombination51) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Shift

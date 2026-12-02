module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Shift.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def andCombination0 : Combination (relations .and) := []

theorem andChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[0]'(by change 0 < 52; decide))))
    (combination (relations .and) andCombination0) = true := by kernel_rfl

def andCombination1 : Combination (relations .and) := [(constant (1 : F),⟨46,by change 46 < 120; decide⟩)]

theorem andChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[1]'(by change 1 < 52; decide))))
    (combination (relations .and) andCombination1) = true := by kernel_rfl

def andCombination2 : Combination (relations .and) := [(constant (1 : F),⟨47,by change 47 < 120; decide⟩)]

theorem andChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[2]'(by change 2 < 52; decide))))
    (combination (relations .and) andCombination2) = true := by kernel_rfl

def andCombination3 : Combination (relations .and) := [(constant (1 : F),⟨48,by change 48 < 120; decide⟩)]

theorem andChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[3]'(by change 3 < 52; decide))))
    (combination (relations .and) andCombination3) = true := by kernel_rfl

def andCombination4 : Combination (relations .and) := [(constant (1 : F),⟨45,by change 45 < 120; decide⟩)]

theorem andChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[4]'(by change 4 < 52; decide))))
    (combination (relations .and) andCombination4) = true := by kernel_rfl

def andCombination5 : Combination (relations .and) := [(constant (1 : F),⟨50,by change 50 < 120; decide⟩)]

theorem andChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[5]'(by change 5 < 52; decide))))
    (combination (relations .and) andCombination5) = true := by kernel_rfl

def andCombination6 : Combination (relations .and) := [(constant (1 : F),⟨51,by change 51 < 120; decide⟩)]

theorem andChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[6]'(by change 6 < 52; decide))))
    (combination (relations .and) andCombination6) = true := by kernel_rfl

def andCombination7 : Combination (relations .and) := [(constant (1 : F),⟨52,by change 52 < 120; decide⟩)]

theorem andChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[7]'(by change 7 < 52; decide))))
    (combination (relations .and) andCombination7) = true := by kernel_rfl

def andCombination8 : Combination (relations .and) := [(constant (1 : F),⟨53,by change 53 < 120; decide⟩)]

theorem andChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[8]'(by change 8 < 52; decide))))
    (combination (relations .and) andCombination8) = true := by kernel_rfl

def andCombination9 : Combination (relations .and) := [(constant (1 : F),⟨54,by change 54 < 120; decide⟩)]

theorem andChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[9]'(by change 9 < 52; decide))))
    (combination (relations .and) andCombination9) = true := by kernel_rfl

def andCombination10 : Combination (relations .and) := [(constant (1 : F),⟨55,by change 55 < 120; decide⟩)]

theorem andChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[10]'(by change 10 < 52; decide))))
    (combination (relations .and) andCombination10) = true := by kernel_rfl

def andCombination11 : Combination (relations .and) := [(constant (1 : F),⟨56,by change 56 < 120; decide⟩)]

theorem andChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[11]'(by change 11 < 52; decide))))
    (combination (relations .and) andCombination11) = true := by kernel_rfl

def andCombination12 : Combination (relations .and) := [(constant (1 : F),⟨57,by change 57 < 120; decide⟩)]

theorem andChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[12]'(by change 12 < 52; decide))))
    (combination (relations .and) andCombination12) = true := by kernel_rfl

def andCombination13 : Combination (relations .and) := []

theorem andChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[13]'(by change 13 < 52; decide))))
    (combination (relations .and) andCombination13) = true := by kernel_rfl

def andCombination14 : Combination (relations .and) := [(constant (1 : F),⟨59,by change 59 < 120; decide⟩)]

theorem andChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[14]'(by change 14 < 52; decide))))
    (combination (relations .and) andCombination14) = true := by kernel_rfl

def andCombination15 : Combination (relations .and) := [(constant (1 : F),⟨60,by change 60 < 120; decide⟩)]

theorem andChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[15]'(by change 15 < 52; decide))))
    (combination (relations .and) andCombination15) = true := by kernel_rfl

def andCombination16 : Combination (relations .and) := [(constant (1 : F),⟨61,by change 61 < 120; decide⟩)]

theorem andChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[16]'(by change 16 < 52; decide))))
    (combination (relations .and) andCombination16) = true := by kernel_rfl

def andCombination17 : Combination (relations .and) := [(constant (1 : F),⟨62,by change 62 < 120; decide⟩)]

theorem andChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[17]'(by change 17 < 52; decide))))
    (combination (relations .and) andCombination17) = true := by kernel_rfl

def andCombination18 : Combination (relations .and) := [(constant (1 : F),⟨63,by change 63 < 120; decide⟩)]

theorem andChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[18]'(by change 18 < 52; decide))))
    (combination (relations .and) andCombination18) = true := by kernel_rfl

def andCombination19 : Combination (relations .and) := [(constant (1 : F),⟨64,by change 64 < 120; decide⟩)]

theorem andChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[19]'(by change 19 < 52; decide))))
    (combination (relations .and) andCombination19) = true := by kernel_rfl

def andCombination20 : Combination (relations .and) := [(constant (1 : F),⟨65,by change 65 < 120; decide⟩)]

theorem andChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[20]'(by change 20 < 52; decide))))
    (combination (relations .and) andCombination20) = true := by kernel_rfl

def andCombination21 : Combination (relations .and) := [(constant (1 : F),⟨66,by change 66 < 120; decide⟩)]

theorem andChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[21]'(by change 21 < 52; decide))))
    (combination (relations .and) andCombination21) = true := by kernel_rfl

def andCombination22 : Combination (relations .and) := []

theorem andChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[22]'(by change 22 < 52; decide))))
    (combination (relations .and) andCombination22) = true := by kernel_rfl

def andCombination23 : Combination (relations .and) := [(constant (1 : F),⟨68,by change 68 < 120; decide⟩)]

theorem andChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[23]'(by change 23 < 52; decide))))
    (combination (relations .and) andCombination23) = true := by kernel_rfl

def andCombination24 : Combination (relations .and) := [(constant (1 : F),⟨69,by change 69 < 120; decide⟩)]

theorem andChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[24]'(by change 24 < 52; decide))))
    (combination (relations .and) andCombination24) = true := by kernel_rfl

def andCombination25 : Combination (relations .and) := [(constant (1 : F),⟨70,by change 70 < 120; decide⟩)]

theorem andChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[25]'(by change 25 < 52; decide))))
    (combination (relations .and) andCombination25) = true := by kernel_rfl

def andCombination26 : Combination (relations .and) := [(constant (1 : F),⟨71,by change 71 < 120; decide⟩)]

theorem andChecked26 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[26]'(by change 26 < 52; decide))))
    (combination (relations .and) andCombination26) = true := by kernel_rfl

def andCombination27 : Combination (relations .and) := [(constant (1 : F),⟨72,by change 72 < 120; decide⟩)]

theorem andChecked27 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[27]'(by change 27 < 52; decide))))
    (combination (relations .and) andCombination27) = true := by kernel_rfl

def andCombination28 : Combination (relations .and) := [(constant (1 : F),⟨73,by change 73 < 120; decide⟩)]

theorem andChecked28 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[28]'(by change 28 < 52; decide))))
    (combination (relations .and) andCombination28) = true := by kernel_rfl

def andCombination29 : Combination (relations .and) := [(constant (1 : F),⟨74,by change 74 < 120; decide⟩)]

theorem andChecked29 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[29]'(by change 29 < 52; decide))))
    (combination (relations .and) andCombination29) = true := by kernel_rfl

def andCombination30 : Combination (relations .and) := [(constant (1 : F),⟨75,by change 75 < 120; decide⟩)]

theorem andChecked30 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[30]'(by change 30 < 52; decide))))
    (combination (relations .and) andCombination30) = true := by kernel_rfl

def andCombination31 : Combination (relations .and) := []

theorem andChecked31 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[31]'(by change 31 < 52; decide))))
    (combination (relations .and) andCombination31) = true := by kernel_rfl

def andCombination32 : Combination (relations .and) := [(constant (1 : F),⟨77,by change 77 < 120; decide⟩)]

theorem andChecked32 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[32]'(by change 32 < 52; decide))))
    (combination (relations .and) andCombination32) = true := by kernel_rfl

def andCombination33 : Combination (relations .and) := [(constant (1 : F),⟨78,by change 78 < 120; decide⟩)]

theorem andChecked33 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[33]'(by change 33 < 52; decide))))
    (combination (relations .and) andCombination33) = true := by kernel_rfl

def andCombination34 : Combination (relations .and) := [(constant (1 : F),⟨79,by change 79 < 120; decide⟩)]

theorem andChecked34 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[34]'(by change 34 < 52; decide))))
    (combination (relations .and) andCombination34) = true := by kernel_rfl

def andCombination35 : Combination (relations .and) := [(constant (1 : F),⟨80,by change 80 < 120; decide⟩)]

theorem andChecked35 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[35]'(by change 35 < 52; decide))))
    (combination (relations .and) andCombination35) = true := by kernel_rfl

def andCombination36 : Combination (relations .and) := [(constant (1 : F),⟨81,by change 81 < 120; decide⟩)]

theorem andChecked36 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[36]'(by change 36 < 52; decide))))
    (combination (relations .and) andCombination36) = true := by kernel_rfl

def andCombination37 : Combination (relations .and) := [(constant (1 : F),⟨82,by change 82 < 120; decide⟩)]

theorem andChecked37 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[37]'(by change 37 < 52; decide))))
    (combination (relations .and) andCombination37) = true := by kernel_rfl

def andCombination38 : Combination (relations .and) := [(constant (1 : F),⟨83,by change 83 < 120; decide⟩)]

theorem andChecked38 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[38]'(by change 38 < 52; decide))))
    (combination (relations .and) andCombination38) = true := by kernel_rfl

def andCombination39 : Combination (relations .and) := [(constant (1 : F),⟨84,by change 84 < 120; decide⟩)]

theorem andChecked39 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[39]'(by change 39 < 52; decide))))
    (combination (relations .and) andCombination39) = true := by kernel_rfl

def andCombination40 : Combination (relations .and) := []

theorem andChecked40 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[40]'(by change 40 < 52; decide))))
    (combination (relations .and) andCombination40) = true := by kernel_rfl

def andCombination41 : Combination (relations .and) := [(constant (1 : F),⟨24,by change 24 < 120; decide⟩)]

theorem andChecked41 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[41]'(by change 41 < 52; decide))))
    (combination (relations .and) andCombination41) = true := by kernel_rfl

def andCombination42 : Combination (relations .and) := [(constant (1 : F),⟨25,by change 25 < 120; decide⟩)]

theorem andChecked42 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[42]'(by change 42 < 52; decide))))
    (combination (relations .and) andCombination42) = true := by kernel_rfl

def andCombination43 : Combination (relations .and) := [(multiply (constant (2013235201 : F)) (atom ⟨122,by decide⟩),⟨85,by change 85 < 120; decide⟩), (constant (1 : F),⟨116,by change 116 < 120; decide⟩), (constant (1761638399 : F),⟨85,by change 85 < 120; decide⟩), (multiply (constant (1069547521 : F)) (atom ⟨30,by decide⟩),⟨85,by change 85 < 120; decide⟩), (multiply (constant (943718400 : F)) (atom ⟨0,by decide⟩),⟨85,by change 85 < 120; decide⟩)]

theorem andChecked43 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[43]'(by change 43 < 52; decide))))
    (combination (relations .and) andCombination43) = true := by kernel_rfl

def andCombination44 : Combination (relations .and) := [(constant (1 : F),⟨86,by change 86 < 120; decide⟩), (constant (2013235201 : F),⟨85,by change 85 < 120; decide⟩)]

theorem andChecked44 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[44]'(by change 44 < 52; decide))))
    (combination (relations .and) andCombination44) = true := by kernel_rfl

def andCombination45 : Combination (relations .and) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem andChecked45 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[45]'(by change 45 < 52; decide))))
    (combination (relations .and) andCombination45) = true := by kernel_rfl

def andCombination46 : Combination (relations .and) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem andChecked46 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[46]'(by change 46 < 52; decide))))
    (combination (relations .and) andCombination46) = true := by kernel_rfl

def andCombination47 : Combination (relations .and) := []

theorem andChecked47 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[47]'(by change 47 < 52; decide))))
    (combination (relations .and) andCombination47) = true := by kernel_rfl

def andCombination48 : Combination (relations .and) := []

theorem andChecked48 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[48]'(by change 48 < 52; decide))))
    (combination (relations .and) andCombination48) = true := by kernel_rfl

def andCombination49 : Combination (relations .and) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem andChecked49 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[49]'(by change 49 < 52; decide))))
    (combination (relations .and) andCombination49) = true := by kernel_rfl

def andCombination50 : Combination (relations .and) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem andChecked50 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[50]'(by change 50 < 52; decide))))
    (combination (relations .and) andCombination50) = true := by kernel_rfl

def andCombination51 : Combination (relations .and) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem andChecked51 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .and) (targets[51]'(by change 51 < 52; decide))))
    (combination (relations .and) andCombination51) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Shift

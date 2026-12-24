module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.Shift.Projection

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def xorCombination0 : Combination (relations .xor) := []

theorem xorChecked0 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[0]'(by change 0 < 52; decide))))
    (combination (relations .xor) xorCombination0) = true := by kernel_rfl

def xorCombination1 : Combination (relations .xor) := [(constant (1 : F),⟨46,by change 46 < 120; decide⟩)]

theorem xorChecked1 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[1]'(by change 1 < 52; decide))))
    (combination (relations .xor) xorCombination1) = true := by kernel_rfl

def xorCombination2 : Combination (relations .xor) := [(constant (1 : F),⟨47,by change 47 < 120; decide⟩)]

theorem xorChecked2 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[2]'(by change 2 < 52; decide))))
    (combination (relations .xor) xorCombination2) = true := by kernel_rfl

def xorCombination3 : Combination (relations .xor) := [(constant (1 : F),⟨48,by change 48 < 120; decide⟩)]

theorem xorChecked3 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[3]'(by change 3 < 52; decide))))
    (combination (relations .xor) xorCombination3) = true := by kernel_rfl

def xorCombination4 : Combination (relations .xor) := [(constant (1 : F),⟨45,by change 45 < 120; decide⟩)]

theorem xorChecked4 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[4]'(by change 4 < 52; decide))))
    (combination (relations .xor) xorCombination4) = true := by kernel_rfl

def xorCombination5 : Combination (relations .xor) := [(constant (1 : F),⟨50,by change 50 < 120; decide⟩)]

theorem xorChecked5 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[5]'(by change 5 < 52; decide))))
    (combination (relations .xor) xorCombination5) = true := by kernel_rfl

def xorCombination6 : Combination (relations .xor) := [(constant (1 : F),⟨51,by change 51 < 120; decide⟩)]

theorem xorChecked6 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[6]'(by change 6 < 52; decide))))
    (combination (relations .xor) xorCombination6) = true := by kernel_rfl

def xorCombination7 : Combination (relations .xor) := [(constant (1 : F),⟨52,by change 52 < 120; decide⟩)]

theorem xorChecked7 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[7]'(by change 7 < 52; decide))))
    (combination (relations .xor) xorCombination7) = true := by kernel_rfl

def xorCombination8 : Combination (relations .xor) := [(constant (1 : F),⟨53,by change 53 < 120; decide⟩)]

theorem xorChecked8 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[8]'(by change 8 < 52; decide))))
    (combination (relations .xor) xorCombination8) = true := by kernel_rfl

def xorCombination9 : Combination (relations .xor) := [(constant (1 : F),⟨54,by change 54 < 120; decide⟩)]

theorem xorChecked9 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[9]'(by change 9 < 52; decide))))
    (combination (relations .xor) xorCombination9) = true := by kernel_rfl

def xorCombination10 : Combination (relations .xor) := [(constant (1 : F),⟨55,by change 55 < 120; decide⟩)]

theorem xorChecked10 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[10]'(by change 10 < 52; decide))))
    (combination (relations .xor) xorCombination10) = true := by kernel_rfl

def xorCombination11 : Combination (relations .xor) := [(constant (1 : F),⟨56,by change 56 < 120; decide⟩)]

theorem xorChecked11 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[11]'(by change 11 < 52; decide))))
    (combination (relations .xor) xorCombination11) = true := by kernel_rfl

def xorCombination12 : Combination (relations .xor) := [(constant (1 : F),⟨57,by change 57 < 120; decide⟩)]

theorem xorChecked12 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[12]'(by change 12 < 52; decide))))
    (combination (relations .xor) xorCombination12) = true := by kernel_rfl

def xorCombination13 : Combination (relations .xor) := []

theorem xorChecked13 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[13]'(by change 13 < 52; decide))))
    (combination (relations .xor) xorCombination13) = true := by kernel_rfl

def xorCombination14 : Combination (relations .xor) := [(constant (1 : F),⟨59,by change 59 < 120; decide⟩)]

theorem xorChecked14 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[14]'(by change 14 < 52; decide))))
    (combination (relations .xor) xorCombination14) = true := by kernel_rfl

def xorCombination15 : Combination (relations .xor) := [(constant (1 : F),⟨60,by change 60 < 120; decide⟩)]

theorem xorChecked15 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[15]'(by change 15 < 52; decide))))
    (combination (relations .xor) xorCombination15) = true := by kernel_rfl

def xorCombination16 : Combination (relations .xor) := [(constant (1 : F),⟨61,by change 61 < 120; decide⟩)]

theorem xorChecked16 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[16]'(by change 16 < 52; decide))))
    (combination (relations .xor) xorCombination16) = true := by kernel_rfl

def xorCombination17 : Combination (relations .xor) := [(constant (1 : F),⟨62,by change 62 < 120; decide⟩)]

theorem xorChecked17 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[17]'(by change 17 < 52; decide))))
    (combination (relations .xor) xorCombination17) = true := by kernel_rfl

def xorCombination18 : Combination (relations .xor) := [(constant (1 : F),⟨63,by change 63 < 120; decide⟩)]

theorem xorChecked18 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[18]'(by change 18 < 52; decide))))
    (combination (relations .xor) xorCombination18) = true := by kernel_rfl

def xorCombination19 : Combination (relations .xor) := [(constant (1 : F),⟨64,by change 64 < 120; decide⟩)]

theorem xorChecked19 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[19]'(by change 19 < 52; decide))))
    (combination (relations .xor) xorCombination19) = true := by kernel_rfl

def xorCombination20 : Combination (relations .xor) := [(constant (1 : F),⟨65,by change 65 < 120; decide⟩)]

theorem xorChecked20 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[20]'(by change 20 < 52; decide))))
    (combination (relations .xor) xorCombination20) = true := by kernel_rfl

def xorCombination21 : Combination (relations .xor) := [(constant (1 : F),⟨66,by change 66 < 120; decide⟩)]

theorem xorChecked21 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[21]'(by change 21 < 52; decide))))
    (combination (relations .xor) xorCombination21) = true := by kernel_rfl

def xorCombination22 : Combination (relations .xor) := []

theorem xorChecked22 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[22]'(by change 22 < 52; decide))))
    (combination (relations .xor) xorCombination22) = true := by kernel_rfl

def xorCombination23 : Combination (relations .xor) := [(constant (1 : F),⟨68,by change 68 < 120; decide⟩)]

theorem xorChecked23 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[23]'(by change 23 < 52; decide))))
    (combination (relations .xor) xorCombination23) = true := by kernel_rfl

def xorCombination24 : Combination (relations .xor) := [(constant (1 : F),⟨69,by change 69 < 120; decide⟩)]

theorem xorChecked24 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[24]'(by change 24 < 52; decide))))
    (combination (relations .xor) xorCombination24) = true := by kernel_rfl

def xorCombination25 : Combination (relations .xor) := [(constant (1 : F),⟨70,by change 70 < 120; decide⟩)]

theorem xorChecked25 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[25]'(by change 25 < 52; decide))))
    (combination (relations .xor) xorCombination25) = true := by kernel_rfl

def xorCombination26 : Combination (relations .xor) := [(constant (1 : F),⟨71,by change 71 < 120; decide⟩)]

theorem xorChecked26 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[26]'(by change 26 < 52; decide))))
    (combination (relations .xor) xorCombination26) = true := by kernel_rfl

def xorCombination27 : Combination (relations .xor) := [(constant (1 : F),⟨72,by change 72 < 120; decide⟩)]

theorem xorChecked27 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[27]'(by change 27 < 52; decide))))
    (combination (relations .xor) xorCombination27) = true := by kernel_rfl

def xorCombination28 : Combination (relations .xor) := [(constant (1 : F),⟨73,by change 73 < 120; decide⟩)]

theorem xorChecked28 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[28]'(by change 28 < 52; decide))))
    (combination (relations .xor) xorCombination28) = true := by kernel_rfl

def xorCombination29 : Combination (relations .xor) := [(constant (1 : F),⟨74,by change 74 < 120; decide⟩)]

theorem xorChecked29 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[29]'(by change 29 < 52; decide))))
    (combination (relations .xor) xorCombination29) = true := by kernel_rfl

def xorCombination30 : Combination (relations .xor) := [(constant (1 : F),⟨75,by change 75 < 120; decide⟩)]

theorem xorChecked30 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[30]'(by change 30 < 52; decide))))
    (combination (relations .xor) xorCombination30) = true := by kernel_rfl

def xorCombination31 : Combination (relations .xor) := []

theorem xorChecked31 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[31]'(by change 31 < 52; decide))))
    (combination (relations .xor) xorCombination31) = true := by kernel_rfl

def xorCombination32 : Combination (relations .xor) := [(constant (1 : F),⟨77,by change 77 < 120; decide⟩)]

theorem xorChecked32 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[32]'(by change 32 < 52; decide))))
    (combination (relations .xor) xorCombination32) = true := by kernel_rfl

def xorCombination33 : Combination (relations .xor) := [(constant (1 : F),⟨78,by change 78 < 120; decide⟩)]

theorem xorChecked33 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[33]'(by change 33 < 52; decide))))
    (combination (relations .xor) xorCombination33) = true := by kernel_rfl

def xorCombination34 : Combination (relations .xor) := [(constant (1 : F),⟨79,by change 79 < 120; decide⟩)]

theorem xorChecked34 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[34]'(by change 34 < 52; decide))))
    (combination (relations .xor) xorCombination34) = true := by kernel_rfl

def xorCombination35 : Combination (relations .xor) := [(constant (1 : F),⟨80,by change 80 < 120; decide⟩)]

theorem xorChecked35 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[35]'(by change 35 < 52; decide))))
    (combination (relations .xor) xorCombination35) = true := by kernel_rfl

def xorCombination36 : Combination (relations .xor) := [(constant (1 : F),⟨81,by change 81 < 120; decide⟩)]

theorem xorChecked36 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[36]'(by change 36 < 52; decide))))
    (combination (relations .xor) xorCombination36) = true := by kernel_rfl

def xorCombination37 : Combination (relations .xor) := [(constant (1 : F),⟨82,by change 82 < 120; decide⟩)]

theorem xorChecked37 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[37]'(by change 37 < 52; decide))))
    (combination (relations .xor) xorCombination37) = true := by kernel_rfl

def xorCombination38 : Combination (relations .xor) := [(constant (1 : F),⟨83,by change 83 < 120; decide⟩)]

theorem xorChecked38 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[38]'(by change 38 < 52; decide))))
    (combination (relations .xor) xorCombination38) = true := by kernel_rfl

def xorCombination39 : Combination (relations .xor) := [(constant (1 : F),⟨84,by change 84 < 120; decide⟩)]

theorem xorChecked39 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[39]'(by change 39 < 52; decide))))
    (combination (relations .xor) xorCombination39) = true := by kernel_rfl

def xorCombination40 : Combination (relations .xor) := []

theorem xorChecked40 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[40]'(by change 40 < 52; decide))))
    (combination (relations .xor) xorCombination40) = true := by kernel_rfl

def xorCombination41 : Combination (relations .xor) := [(constant (1 : F),⟨24,by change 24 < 120; decide⟩)]

theorem xorChecked41 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[41]'(by change 41 < 52; decide))))
    (combination (relations .xor) xorCombination41) = true := by kernel_rfl

def xorCombination42 : Combination (relations .xor) := [(constant (1 : F),⟨25,by change 25 < 120; decide⟩)]

theorem xorChecked42 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[42]'(by change 42 < 52; decide))))
    (combination (relations .xor) xorCombination42) = true := by kernel_rfl

def xorCombination43 : Combination (relations .xor) := [(multiply (constant (2013235201 : F)) (atom ⟨122,by decide⟩),⟨85,by change 85 < 120; decide⟩), (constant (1 : F),⟨116,by change 116 < 120; decide⟩), (constant (1761638399 : F),⟨85,by change 85 < 120; decide⟩), (multiply (constant (1069547521 : F)) (atom ⟨30,by decide⟩),⟨85,by change 85 < 120; decide⟩), (multiply (constant (943718400 : F)) (atom ⟨0,by decide⟩),⟨85,by change 85 < 120; decide⟩)]

theorem xorChecked43 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[43]'(by change 43 < 52; decide))))
    (combination (relations .xor) xorCombination43) = true := by kernel_rfl

def xorCombination44 : Combination (relations .xor) := [(constant (1 : F),⟨86,by change 86 < 120; decide⟩), (constant (2013235201 : F),⟨85,by change 85 < 120; decide⟩)]

theorem xorChecked44 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[44]'(by change 44 < 52; decide))))
    (combination (relations .xor) xorCombination44) = true := by kernel_rfl

def xorCombination45 : Combination (relations .xor) := [(constant (1 : F),⟨89,by change 89 < 120; decide⟩)]

theorem xorChecked45 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[45]'(by change 45 < 52; decide))))
    (combination (relations .xor) xorCombination45) = true := by kernel_rfl

def xorCombination46 : Combination (relations .xor) := [(constant (1 : F),⟨90,by change 90 < 120; decide⟩)]

theorem xorChecked46 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[46]'(by change 46 < 52; decide))))
    (combination (relations .xor) xorCombination46) = true := by kernel_rfl

def xorCombination47 : Combination (relations .xor) := []

theorem xorChecked47 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[47]'(by change 47 < 52; decide))))
    (combination (relations .xor) xorCombination47) = true := by kernel_rfl

def xorCombination48 : Combination (relations .xor) := []

theorem xorChecked48 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[48]'(by change 48 < 52; decide))))
    (combination (relations .xor) xorCombination48) = true := by kernel_rfl

def xorCombination49 : Combination (relations .xor) := [(constant (1 : F),⟨117,by change 117 < 120; decide⟩)]

theorem xorChecked49 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[49]'(by change 49 < 52; decide))))
    (combination (relations .xor) xorCombination49) = true := by kernel_rfl

def xorCombination50 : Combination (relations .xor) := [(constant (1 : F),⟨118,by change 118 < 120; decide⟩)]

theorem xorChecked50 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[50]'(by change 50 < 52; decide))))
    (combination (relations .xor) xorCombination50) = true := by kernel_rfl

def xorCombination51 : Combination (relations .xor) := [(constant (1 : F),⟨119,by change 119 < 120; decide⟩)]

theorem xorChecked51 : equal
    (CleanExpression.polynomial (Fin.ofNat 137)
      (UnifiedReduced.Modular.FrameConstruction.substitute (targetSymbol .xor) (targets[51]'(by change 51 < 52; decide))))
    (combination (relations .xor) xorCombination51) = true := by kernel_rfl

end Airbender.Compiler.CPUCompleteness.Shift

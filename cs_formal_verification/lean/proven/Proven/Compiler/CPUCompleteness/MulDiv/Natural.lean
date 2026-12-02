module
public import Proven.Compiler.CPUCompleteness.MulDiv.Model

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem nat_word_value (n : Nat) : (natWord n).value = n := by
  exact Nat.mod_add_div n 65536

theorem nat_word_bound (n : Nat) (bound : n < 4294967296) : (natWord n).Bounded := by
  change n%65536 < 65536 ∧ n/65536 < 65536
  constructor <;> omega

theorem quotient_bound (mode : Mode) (args : Arguments) : quotient mode args < 4294967296 := by
  have left := args.left.isLt
  have divide := Nat.div_le_self args.left.toNat args.right.toNat
  unfold quotient
  split
  · split <;> omega
  · exact left

theorem remainder_bound (mode : Mode) (args : Arguments) : remainder mode args < 4294967296 := by
  have left := args.left.isLt
  have mod := Nat.mod_le args.left.toNat args.right.toNat
  unfold remainder
  split
  · split <;> omega
  · decide

theorem qword_bound (mode : Mode) (args : Arguments) : (qword mode args).Bounded :=
  nat_word_bound _ (quotient_bound mode args)

theorem rword_bound (mode : Mode) (args : Arguments) : (rword mode args).Bounded :=
  nat_word_bound _ (remainder_bound mode args)

theorem total_division (mode : Mode) (args : Arguments) (division : mode.division = true) :
    (qword mode args).value*(dword args).value+(rword mode args).value = args.left.toNat := by
  simp only [qword,rword,dword,nat_word_value,Word.ofBitVec_value,quotient,remainder,division,ite_true]
  split
  · simp_all
  · calc
      _ = args.left.toNat%args.right.toNat+args.right.toNat*(args.left.toNat/args.right.toNat) := by ring
      _ = _ := Nat.mod_add_div _ _

theorem low_division (mode : Mode) (args : Arguments) (division : mode.division = true) :
    low mode args = Word.ofBitVec args.left := by
  dsimp only [low,ProductConstruction.low]
  rw [total_division mode args division,Nat.mod_eq_of_lt args.left.isLt]
  rfl

theorem high_division (mode : Mode) (args : Arguments) (division : mode.division = true) : high mode args = ⟨0,0⟩ := by
  dsimp only [high,ProductConstruction.high]
  rw [total_division mode args division,Nat.div_eq_of_lt args.left.isLt]

theorem low_bound (mode : Mode) (args : Arguments) : (low mode args).Bounded := by
  apply nat_word_bound
  exact Nat.mod_lt _ (by decide)

theorem high_bound (mode : Mode) (args : Arguments) : (high mode args).Bounded := by
  apply nat_word_bound
  have total := ProductConstruction.constructed_total_bound (qword mode args) (dword args) (rword mode args)
    (qword_bound mode args) (Word.ofBitVec_bound _) (rword_bound mode args)
  omega

theorem output_bound (mode : Mode) (args : Arguments) : (output mode args).Bounded := by
  cases mode
  · exact low_bound _ _
  · exact high_bound _ _
  · exact qword_bound _ _
  · exact rword_bound _ _

theorem extra_bound (mode : Mode) (args : Arguments) : (extra mode args).Bounded := by
  cases mode
  · exact high_bound _ _
  · exact low_bound _ _
  · exact rword_bound _ _
  · exact qword_bound _ _

theorem carries_bound (mode : Mode) (args : Arguments) (i : Fin 3) : carries mode args i < 8192 :=
  ProductConstruction.constructed_carry_range _ _ _ (qword_bound mode args) (Word.ofBitVec_bound _) (rword_bound mode args) i

theorem qword_multiplication (mode : Mode) (args : Arguments) (mul : mode.division = false) :
    qword mode args = Word.ofBitVec args.left := by
  simp [qword,quotient,mul,natWord,Word.ofBitVec,limbBase]

theorem rword_multiplication (mode : Mode) (args : Arguments) (mul : mode.division = false) :
    rword mode args = ⟨0,0⟩ := by
  simp [rword,remainder,mul,natWord]

end Airbender.Compiler.CPUCompleteness.MulDiv

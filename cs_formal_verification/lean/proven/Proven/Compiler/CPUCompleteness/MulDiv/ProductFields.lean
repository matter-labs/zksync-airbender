module
public import Proven.Compiler.CPUCompleteness.MulDiv.ProductNatural
public import Human.Compiler.NativeArithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- The four byte-column residuals retain each native product equation. -/
def productResidual (q d r low high : Word) (carry : Fin 3 → Nat) : Fin 4 → F
  | 0 => (q.lo%256 : Nat)*(d.lo%256 : Nat)+(q.lo%256 : Nat)*((d.lo : F)-(d.lo%256 : Nat))+
      ((q.lo : F)-(q.lo%256 : Nat))*(d.lo%256 : Nat)+(r.lo : Nat)-65536*(carry 0 : Nat)-(low.lo : Nat)
  | 1 => (q.lo%256 : Nat)*(d.hi%256 : Nat)+(q.lo%256 : Nat)*((d.hi : F)-(d.hi%256 : Nat))+
      (-30720)*((q.lo : F)-(q.lo%256 : Nat))*((d.lo : F)-(d.lo%256 : Nat))+
      ((q.lo : F)-(q.lo%256 : Nat))*(d.hi%256 : Nat)+(q.hi%256 : Nat)*(d.lo%256 : Nat)+
      (q.hi%256 : Nat)*((d.lo : F)-(d.lo%256 : Nat))+((q.hi : F)-(q.hi%256 : Nat))*(d.lo%256 : Nat)+
      (r.hi : Nat)+(carry 0 : Nat)-65536*(carry 1 : Nat)-(low.hi : Nat)
  | 2 => (-30720)*((q.lo : F)-(q.lo%256 : Nat))*((d.hi : F)-(d.hi%256 : Nat))+
      (q.hi%256 : Nat)*(d.hi%256 : Nat)+(q.hi%256 : Nat)*((d.hi : F)-(d.hi%256 : Nat))+
      (-30720)*((q.hi : F)-(q.hi%256 : Nat))*((d.lo : F)-(d.lo%256 : Nat))+
      ((q.hi : F)-(q.hi%256 : Nat))*(d.hi%256 : Nat)+(carry 1 : Nat)-65536*(carry 2 : Nat)-(high.lo : Nat)
  | 3 => (-30720)*((q.hi : F)-(q.hi%256 : Nat))*((d.hi : F)-(d.hi%256 : Nat))+(carry 2 : Nat)-(high.hi : Nat)

theorem byte_upper (n : Nat) : (n : F)-(n%256 : Nat) = 256*((n/256 : Nat) : F) := by
  have split := congrArg (fun n : Nat => (n : F)) (Nat.mod_add_div n 256)
  push_cast at split
  linear_combination -split

theorem upper_product (a b : F) : (-30720 : F)*(256*a)*(256*b) = a*b := by
  have inverse : (-30720 : F)*65536 = 1 := by decide +kernel
  linear_combination a*b*inverse

theorem product_fields (q d r : Word) (i : Fin 4) :
    productResidual q d r (ProductConstruction.low q d r) (ProductConstruction.high q d r)
      (ProductConstruction.carries q d r) i = 0 := by
  have law := congrArg (fun n : Nat => (n : F)) (ProductConstruction.constructed_columns q d r i)
  fin_cases i
  all_goals dsimp only [productResidual]
  all_goals simp only [byte_upper,upper_product]
  all_goals dsimp only [productColumns,productColumnOutputs] at law
  all_goals push_cast at law
  all_goals linear_combination law

end Airbender.Compiler.CPUCompleteness.MulDiv

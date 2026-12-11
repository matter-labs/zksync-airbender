module
public import Proven.Arithmetic.Convolution
public import Proven.Arithmetic.Multiplication
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv.ProductConstruction
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Raw columns before carry propagation; four existing byte_product identities suffice. -/
def raw (q d r : Word) : Fin 4 → Nat
  | 0 => byteCross q.lo d.lo + r.lo
  | 1 => byteHigh q.lo d.lo + byteCross q.lo d.hi + byteCross q.hi d.lo + r.hi
  | 2 => byteHigh q.lo d.hi + byteHigh q.hi d.lo + byteCross q.hi d.hi
  | 3 => byteHigh q.hi d.hi

def carry0 (q d r : Word) : Nat := raw q d r 0 / 65536
def carry1 (q d r : Word) : Nat := (raw q d r 1 + carry0 q d r) / 65536
def carry2 (q d r : Word) : Nat := (raw q d r 2 + carry1 q d r) / 65536

def carries (q d r : Word) : Fin 3 → Nat
  | 0 => carry0 q d r
  | 1 => carry1 q d r
  | 2 => carry2 q d r

def low (q d r : Word) : Word :=
  let total := q.value * d.value + r.value
  ⟨total % 4294967296 % 65536, total % 4294967296 / 65536⟩

def high (q d r : Word) : Word :=
  let total := q.value * d.value + r.value
  ⟨total / 4294967296 % 65536, total / 4294967296 / 65536⟩

/-- Pure radix normalization. It needs no range premises and no field argument. -/
theorem normalize_four (x0 x1 x2 x3 total : Nat)
    (packed : total = x0 + 65536*x1 + 4294967296*x2 + 281474976710656*x3) :
    let c0 := x0 / 65536
    let c1 := (x1 + c0) / 65536
    let c2 := (x2 + c1) / 65536
    x0 = total % 4294967296 % 65536 + 65536*c0 ∧
    x1+c0 = total % 4294967296 / 65536 + 65536*c1 ∧
    x2+c1 = total / 4294967296 % 65536 + 65536*c2 ∧
    x3+c2 = total / 4294967296 / 65536 := by
  dsimp only
  have s0 := Nat.mod_add_div x0 65536
  have s1 := Nat.mod_add_div (x1 + x0/65536) 65536
  have s2 := Nat.mod_add_div (x2 + (x1 + x0/65536)/65536) 65536
  have t := Nat.mod_add_div total 4294967296
  have l := Nat.mod_add_div (total % 4294967296) 65536
  have h := Nat.mod_add_div (total / 4294967296) 65536
  have b0 := Nat.mod_lt x0 (by decide : 0 < 65536)
  have b1 := Nat.mod_lt (x1 + x0/65536) (by decide : 0 < 65536)
  have b2 := Nat.mod_lt (x2 + (x1 + x0/65536)/65536) (by decide : 0 < 65536)
  have bt := Nat.mod_lt total (by decide : 0 < 4294967296)
  have bl := Nat.mod_lt (total % 4294967296) (by decide : 0 < 65536)
  have bh := Nat.mod_lt (total / 4294967296) (by decide : 0 < 65536)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- No boundedness is needed for this polynomial identity either. -/
theorem raw_packed (q d r : Word) :
    q.value*d.value+r.value = raw q d r 0 + 65536*raw q d r 1 +
      4294967296*raw q d r 2 + 281474976710656*raw q d r 3 := by
  calc
    _ = q.lo*d.lo + 65536*(q.lo*d.hi+q.hi*d.lo) +
        4294967296*(q.hi*d.hi) + r.lo + 65536*r.hi := by
          dsimp only [Word.value, limbBase]
          ring
    _ = _ := by
      rw [byte_product q.lo d.lo, byte_product q.lo d.hi,
        byte_product q.hi d.lo, byte_product q.hi d.hi]
      simp only [raw]
      ring

/-- Exact relation to the existing source-column definitions. -/
theorem columns_raw (q d r : Word) (carry : Fin 3 → Nat) (i : Fin 4) :
    productColumns q d r carry i = match i with
      | 0 => raw q d r 0
      | 1 => raw q d r 1 + carry 0
      | 2 => raw q d r 2 + carry 1
      | 3 => raw q d r 3 + carry 2 := by
  fin_cases i <;> simp only [productColumns, raw, byteCross, byteHigh] <;> ring

/-- The four NAT equations whose casts imply source assertions22..25. -/
theorem constructed_columns (q d r : Word) (i : Fin 4) :
    productColumns q d r (carries q d r) i =
      productColumnOutputs (low q d r) (high q d r) (carries q d r) i := by
  have normalized := normalize_four (raw q d r 0) (raw q d r 1)
    (raw q d r 2) (raw q d r 3) (q.value*d.value+r.value) (raw_packed q d r)
  dsimp only at normalized
  fin_cases i
  · exact (columns_raw q d r (carries q d r) 0).trans normalized.1
  · exact (columns_raw q d r (carries q d r) 1).trans normalized.2.1
  · exact (columns_raw q d r (carries q d r) 2).trans normalized.2.2.1
  · exact (columns_raw q d r (carries q d r) 3).trans normalized.2.2.2

/-- All actual carry lookups are in13bits; use the existing pair-product bounds. -/
theorem constructed_carry_bounds (q d r : Word)
    (qb : q.Bounded) (db : d.Bounded) (rb : r.Bounded) :
    carry0 q d r ≤ 510 ∧ carry1 q d r ≤ 1020 ∧ carry2 q d r ≤ 510 := by
  have a := byte_product_bounds qb.1 db.1
  have b := byte_product_bounds qb.1 db.2
  have c := byte_product_bounds qb.2 db.1
  have d' := byte_product_bounds qb.2 db.2
  have rl := rb.1
  have rh := rb.2
  change r.lo < 65536 at rl
  change r.hi < 65536 at rh
  have c0 : carry0 q d r ≤ 510 := by dsimp only [carry0, raw]; omega
  have c1 : carry1 q d r ≤ 1020 := by dsimp only [carry1, raw]; omega
  have c2 : carry2 q d r ≤ 510 := by dsimp only [carry2, raw]; omega
  exact ⟨c0,c1,c2⟩

theorem constructed_carry_range (q d r : Word)
    (qb : q.Bounded) (db : d.Bounded) (rb : r.Bounded) (i : Fin 3) :
    carries q d r i < 8192 := by
  have bounds := constructed_carry_bounds q d r qb db rb
  fin_cases i <;> simp only [carries] <;> omega

/-- Needed only to get high-output limb bounds; not used by constructed_columns. -/
theorem constructed_total_bound (q d r : Word)
    (qb : q.Bounded) (db : d.Bounded) (rb : r.Bounded) :
    q.value*d.value+r.value < 18446744073709551616 := by
  have qv := Word.value_lt qb
  have dv := Word.value_lt db
  have rv := Word.value_lt rb
  unfold wordModulus at qv dv rv
  have prod := Nat.mul_le_mul (show q.value ≤ 4294967295 by omega)
    (show d.value ≤ 4294967295 by omega)
  norm_num only [Nat.reduceMul] at prod
  omega

end Airbender.Compiler.CPUCompleteness.MulDiv.ProductConstruction

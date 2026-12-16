module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Bytes
open Modular.FrameConstruction
open _root_.Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option maxRecDepth 32768

/-- Source-byte expressions use the captured inverse of 256. -/
def sourceByte (profile : Profile) (first : Bool) (i : Fin 4) : Expression (ZMod profile.modulus) :=
  let lo := if first then 36 else 42
  let byte := if first then 74 else 76
  match i.val with
  | 0 => v byte
  | 1 => mul (.const profile.byteInv) (sub (v lo) (v byte))
  | 2 => v (byte + 1)
  | _ => mul (.const profile.byteInv) (sub (v (lo + 1)) (v (byte + 1)))

def payload (profile : Profile) (binary : Bool) (i : Fin 4) : Vector (Expression (ZMod profile.modulus)) 8 :=
  let a := sourceByte profile true i
  let b := sourceByte profile false i
  let extra := if i.val = 0 then v 8 else if i.val = 1 then v 9 else v 57
  let part := 58 + 4 * i.val
  if binary then #v[a, add b extra, v part, v (part + 1), v (part + 2), v (part + 3), .const 0, .const 0]
  else #v[.const i.val, a, add (v 57) (v 8), v 10, v part, v (part + 1), v (part + 2), v (part + 3)]

def symbols (profile : Profile) (binary : Bool) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i ∈ Modular.FrameConstruction.columns then v (coordinate i) else
  if i ∈ [8,9,10,36,37,42,43,48,49,50,51,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77] then v i else
  if i = 4 then .const 1 else
  if i = 26 then .const (if binary then 0 else 1) else
  if i = 27 then .const (if binary then 1 else 0) else
  if i = 78 then add (mul (mul (word 36) (word 42)) (.const (4294967296 : ZMod profile.modulus)⁻¹))
    (.const babyBearModulus) else
  if i = 82 then .const (if binary then 3 else 8) else
  if i = 83 then if binary then v 9 else sourceByte profile false 0 else
  if i = 84 then if binary then v 57 else sourceByte profile false 1 else
  if i = 85 then if binary then .const 0 else v 57 else
  if i = 86 ∨ i = 95 ∨ i = 104 ∨ i = 113 then if binary then v 10 else .const 9 else
  if h : 87 ≤ i ∧ i < 95 then (payload profile binary 0)[i - 87] else
  if h : 96 ≤ i ∧ i < 104 then (payload profile binary 1)[i - 96] else
  if h : 105 ≤ i ∧ i < 113 then (payload profile binary 2)[i - 105] else
  if h : 114 ≤ i ∧ i < 122 then (payload profile binary 3)[i - 114] else .const 0

def low (binary : Bool) : Expression (ZMod p) :=
  if binary then add (add (add (add (v 58) (mul (.const 256) (v 59)))
    (add (v 65) (mul (.const 256) (v 62)))) (add (v 68) (mul (.const 256) (v 69))))
    (add (v 71) (mul (.const 256) (v 72)))
  else add (add (add (add (v 58) (mul (.const 256) (v 59)))
    (add (v 62) (mul (.const 256) (v 63)))) (add (v 66) (mul (.const 256) (v 67))))
    (add (v 70) (mul (.const 256) (v 71)))

def high (binary : Bool) : Expression (ZMod p) :=
  if binary then add (add (add (add (v 60) (mul (.const 256) (v 61)))
    (add (v 63) (mul (.const 256) (v 64)))) (add (v 66) (mul (.const 256) (v 67))))
    (add (v 73) (mul (.const 256) (v 70)))
  else add (add (add (add (v 60) (mul (.const 256) (v 61)))
    (add (v 64) (mul (.const 256) (v 65)))) (add (v 68) (mul (.const 256) (v 69))))
    (add (v 72) (mul (.const 256) (v 73)))

def residual (profile : Profile) (binary : Bool) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i = 24 then sub (low binary) (v 50) else
  if i = 25 then sub (high binary) (v 51) else Nop.residual profile i

def check (profile : Profile) (binary : Bool) : Bool :=
  (List.range 120).all (fun i =>
    let e := (Modular.FrameConstruction.equations profile)[i]?.getD (.const 0)
    (Compiler.CleanExpression.inputs (substitute (symbols profile binary) e)).all (fun j => decide (j < 137)) &&
      (Compiler.CleanExpression.inputs (residual profile binary i)).all (fun j => decide (j < 137)) &&
      Compiler.equal (Compiler.CleanExpression.polynomial Nop.slot (substitute (symbols profile binary) e))
        (Compiler.CleanExpression.polynomial Nop.slot (residual profile binary i)))

def materialize (profile : Profile) (binary : Bool) (raw : Nat → ZMod profile.modulus) : Nat → ZMod profile.modulus :=
  fun i => (symbols profile binary i).eval (Verification.environment raw)

end Airbender.UnifiedReduced.Standard.Construction.Bytes

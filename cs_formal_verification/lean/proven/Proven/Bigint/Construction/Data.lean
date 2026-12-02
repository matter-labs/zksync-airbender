module
public import Proven.Bigint.Construction.Model

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true

/-- Every non-inverse coordinate is a deterministic natural helper. The two
    interleaved source/result banks retain the imported port order. -/
def column (args : Arguments) (i : Nat) : Nat :=
  if i = 0 then 1
  else if i = 1 then args.time % 524288
  else if i = 2 then args.time / 524288
  else if i = 3 then args.destination.toNat % 65536
  else if i = 4 then args.destination.toNat / 65536
  else if i < 37 then
    let j := Fin.ofNat 16 (2 * ((i - 5) / 4) + (i - 5) % 2)
    if (i - 5) % 4 < 2 then left args j else written args j
  else if i = 37 then args.sourcePointer.toNat % 65536
  else if i = 38 then args.sourcePointer.toNat / 65536
  else if i < 55 then right args (Fin.ofNat 16 (i - 39))
  else if i = 55 then 2 ^ args.operation.index + 64 * args.carry.toNat
  else if i = 56 then 0
  else if i = 57 then returned args
  else if i = 58 then 0
  else if i < 67 then
    if i = 65 then args.carry.toNat else if i - 59 = args.operation.index then 1 else 0
  else if i < 83 then additiveLimb args (Fin.ofNat 16 (i - 67))
  else if i < 99 then additiveCarry args (i - 82)
  else if i < 115 then left args (Fin.ofNat 16 (i - 99)) % 256
  else if i < 131 then right args (Fin.ofNat 16 (i - 115)) % 256
  else if i < 163 then productLimb args (i - 131)
  else if i < 194 then productAccumulator args (i - 163)
  else if i < 210 then selected args (Fin.ofNat 16 (i - 194))
  else if i = 210 then total args
  else if i = 212 ∨ i = 214 then isZero args
  else if i = 215 then equalResult args
  else if 216 ≤ i ∧ i < 273 then
    let previous := args.previous (Fin.ofNat 19 ((i - 216) / 3))
    if (i - 216) % 3 = 0 then previous % 524288
    else if (i - 216) % 3 = 1 then previous / 524288
    else Trace.Construction.Clock.borrow previous (args.time + 2)
  else 0

/-- Source row construction uses the host inverse only for the two zero tests;
    all operands, results, carries and timestamps are chosen independently. -/
noncomputable def assignment (args : Arguments) (i : Nat) : ZMod babyBearModulus :=
  if i = 211 ∨ i = 213 then (total args : ZMod babyBearModulus)⁻¹ else column args i

end Airbender.Bigint.Construction

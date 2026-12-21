module
public import Fields.Proth120.Defs
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # The Proth120 prime field is a field

`q` is prime (`QPrime`, a claim, proven in `proof/Proof/Fields/Proth120/`), so `F = ZMod q` is Mathlib's field
`ZMod.instField`: `field qPrime`, given `qPrime : QPrime`; whatever needs the field takes `qPrime` as an argument.

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Fields.Proth120

/-- `q` is prime. -/
def QPrime : Prop := q.Prime

/-- `F` is a field, given that `q` is prime. -/
abbrev field (qPrime : QPrime) : Field F := @ZMod.instField q ⟨qPrime⟩

end Fields.Proth120

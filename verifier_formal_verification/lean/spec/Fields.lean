module
public import Fields.BabyBear
public import Fields.Proth120
public import Fields.Checks

@[expose] public section

/-! # The protocol's fields, as Mathlib fields

What a human reads: `Fields/BabyBear/Defs.lean` (BabyBear's quartic extension `E4` and its operations),
`Fields/Proth120/Defs.lean` (the prime `q`), and `Fields/BabyBear.lean`, `Fields/Proth120.lean` (the `Field`s
`E4.field laws` and `Proth120.field qPrime`: which operations they use, given proofs `laws : E4.FieldLaws` and
`qPrime : QPrime` of the claims, proven in `proof/Proof/Fields/`). `Fields/Checks.lean`: they evaluate fast in the
kernel. -/

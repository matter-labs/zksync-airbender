module
public import Mathlib.Data.ZMod.Defs

@[expose] public section

/-! # The Proth120 prime field: the definitions

`Fields/Proth120.lean` states `q` prime, so that Mathlib makes `F` a field. -/

namespace Fields.Proth120

/-- `q = 7·2^120 + 1` (`field/src/proth120.rs:60`, at `av_gkr_compiler@8c24e61e9`). -/
abbrev q : Nat := 7 * 2 ^ 120 + 1
abbrev F := ZMod q

end Fields.Proth120

module

public import Mathlib.Tactic.IntervalCases

/-! Mathlib's `interval_cases` for `Close.lean`. `Close.lean` cannot be a module (it reaches lean-sail, which is not
one), and Lake warns when a file that is not a module imports Mathlib directly, so it imports Mathlib through here. -/

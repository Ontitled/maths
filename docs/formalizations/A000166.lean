import Mathlib.Combinatorics.Derangements.Finite

namespace Maths.OEIS.A000166

/-- A natural number is a perfect power if it is `x ^ m` with `x ≥ 2` and `m ≥ 2`. -/
def IsPerfectPower (a : ℕ) : Prop :=
  ∃ x m : ℕ, 2 ≤ x ∧ 2 ≤ m ∧ a = x ^ m

/-- OEIS A000166 conjecture (Zhi-Wei Sun, 2025): for `n > 2`, the subfactorial
`numDerangements n` is a perfect power only for `n = 4`, where it equals `3 ^ 2`.

Statement only; the proof is intentionally left as `sorry`. -/
theorem subfactorial_perfect_powers {n : ℕ} (hn : 2 < n) :
    IsPerfectPower (numDerangements n) ↔ n = 4 := by
  sorry

end Maths.OEIS.A000166

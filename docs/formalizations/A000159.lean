import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace Maths.OEIS.A000159

/-- The Kaplansky–Riordan coefficient
`c(n, k) = (2n / (2n - k)) * C(2n - k, k) * (n - k)!`, written with natural
division. For `k ≤ n` the division is exact: `(2n / (2n - k)) * C(2n - k, k)`
counts the `k`-matchings of the `2n`-cycle. -/
def menageCoeff (n k : ℕ) : ℕ :=
  2 * n * (2 * n - k).choose k * Nat.factorial (n - k) / (2 * n - k)

/-- OEIS A000159: `a(n) = A058087(n, n - 3)`, the coefficient of `t ^ 3` in the
ménage hit polynomial `U_n(t) = ∑ k, c(n, k) * (t - 1) ^ k`, expanded as
`∑ k ≥ 3, (-1) ^ (k - 3) * C(k, 3) * c(n, k)`. -/
def a159 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 3 n, (-1 : ℤ) ^ (k - 3) * (k.choose 3 : ℤ) * (menageCoeff n k : ℤ)

/-- OEIS A000159 conjecture (Mark van Hoeij, 2019): for `n ≥ 3` and every prime
`p ≠ 3`, `p` divides `a(n) + 2 * a(n + p) + a(n + 2 * p)`.

Statement only; the proof is intentionally left as `sorry`. -/
theorem a159_menage_divisibility {n : ℕ} (hn : 3 ≤ n) {p : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3) :
    (p : ℤ) ∣ a159 n + 2 * a159 (n + p) + a159 (n + 2 * p) := by
  sorry

end Maths.OEIS.A000159

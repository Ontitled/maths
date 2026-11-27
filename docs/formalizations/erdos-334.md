# Erdős 334 — formalization draft

Topic: Smooth additive representations.

Source: https://www.erdosproblems.com/334 (statement fetched 2026-11-27; metadata status open/unformalized, no prize).

## Verdict

Statable as exact optimum + asymptotic targets.

`Smooth y m` means every prime divisor of `m` is at most `y`; summands are positive, matching the usual convention and avoiding a special smoothness convention for `0`. For `n ≥ 2` the defining set is nonempty (`y = n`, `1 + (n-1)`), so `f n` is the least feasible bound once the `sInf` membership lemma is proved. `Find the best function` is open-ended; the theorem-shaped targets are Balog's known exponent and the conjectured `f(n) ≤ n^{o(1)}`, written as `∀ ε > 0`, eventually `f n ≤ n^ε`.

## Lean draft

Compile-checked as a statement-only file in `mathlib-test` (Lean 4.33.1, targeted imports; exit 0 with `sorry` warnings only).

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat

open Filter

namespace Maths.Erdos334

/-- `m` is `y`-smooth: no prime divisor exceeds `y`. This makes `1` smooth
for every `y` and `0` smooth for no finite `y`. -/
def Smooth (y m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ≤ y

/-- The best smoothness bound for writing `n` as a sum of two positive
smooth numbers. For `n ≥ 2` the defining set is nonempty (`y = n`,
`1 + (n - 1)`); for `n < 2` this is the junk value `sInf ∅ = 0`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {y | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ Smooth y a ∧ Smooth y b}

/-- Erdős 334, conjectured bound `f(n) ≤ n ^ o(1)`. STATEMENT ONLY
(`sorry`). -/
theorem erdos_334_subpolynomial :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ ε := by
  sorry

/-- Balog's known bound, with exponent `4 / (9 * sqrt e)`. STATEMENT ONLY
(`sorry`). -/
theorem erdos_334_balog :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) ≤ C * (n : ℝ) ^ (4 / (9 * Real.sqrt (Real.exp 1)) + ε) := by
  sorry

end Maths.Erdos334
```

# Erdős 256 — formalization draft

Topic: Analysis; estimate the Erdős–Szekeres extremal quantity.

Source: https://www.erdosproblems.com/256 (statement fetched 2026-11-27; metadata status open/unformalized, no prize).

## Verdict

Statable as definition + targets; specific lower-bound question disproved.

The page's specific question asks whether some `c > 0` has `log f(n) ≫ n^c`; the same page records Belov–Konyagin's upper bound `log f(n) ≪ (log n)^4`, so that proposition is false. The remaining `Estimate f(n)` request is open-ended. Formal debts: prove `polyMax` is the actual circle maximum (compactness/continuity), prove `f n > 0` (indeed the known `f n > sqrt(2n)`) before reading `Real.log (f n)` asymptotically, and optionally add the strict-exponent variant `f*`.

## Lean draft

Compile-checked as a statement-only file in `mathlib-test` (Lean 4.33.1, targeted imports; exit 0 with `sorry` warnings only).

```lean
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter

namespace Maths.Erdos256

/-- Maximum modulus of `∏ i, (1 - z ^ a i)` on the unit circle. -/
noncomputable def polyMax {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  ⨆ z : Circle, ‖∏ i, (1 - (z : ℂ) ^ a i)‖

/-- Erdős–Szekeres `f(n)`: the infimum, over nondecreasing positive exponent
sequences of length `n`, of the maximum modulus on the unit circle. -/
noncomputable def f (n : ℕ) : ℝ :=
  ⨅ a : {a : Fin n → ℕ // Monotone a ∧ ∀ i, 1 ≤ a i}, polyMax a.1

/-- The specific lower-bound question. The source page records that this is
false (Belov–Konyagin gives `log f(n) ≪ (log n)^4`), so this is a disproved
target, not an open conjecture. STATEMENT ONLY (`sorry`). -/
theorem erdos_256_specific_question :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ c ≤ Real.log (f n) := by
  sorry

/-- Known upper-bound target recorded on the source page. STATEMENT ONLY
(`sorry`). -/
theorem erdos_256_belov_konyagin_upper :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log (f n) ≤ C * (Real.log n) ^ 4 := by
  sorry

end Maths.Erdos256
```

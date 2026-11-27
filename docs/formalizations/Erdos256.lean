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

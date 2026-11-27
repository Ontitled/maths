import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

open Filter Asymptotics

namespace Value1013

noncomputable def h3 (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

/-- Candidate pinned form of "find an asymptotic": existence of a constant.
    NOT source-conjectured; see report. -/
theorem erdos1013_part_i_candidate :
    ∃ c : ℝ, 0 < c ∧ (fun k : ℕ => (h3 k : ℝ)) ~[atTop]
      (fun k : ℕ => c * (k : ℝ) ^ 2 * Real.log k) := by
  sorry

/-- Known lower bound (Davies–Illingworth inversion), already a solved variant upstream. -/
theorem erdos1013_known_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (1 / 2 - ε) * (k : ℝ) ^ 2 * Real.log k ≤ (h3 k : ℝ) := by
  sorry

/-- Known upper bound (Hefty–Horn–King–Pfender inversion; coefficient 2, not 1). -/
theorem erdos1013_known_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (h3 k : ℝ) ≤ (2 + ε) * (k : ℝ) ^ 2 * Real.log k := by
  sorry

end Value1013

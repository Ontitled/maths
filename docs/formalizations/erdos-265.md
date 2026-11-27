# Erdős 265 — formalization draft

Topic: Irrationality; growth with two rational reciprocal sums.

Source: https://www.erdosproblems.com/265 (statement fetched 2026-11-27; metadata status open/unformalized, no prize).

## Verdict

Statable after conventions; original wording ambiguous/open-ended.

The metadata flags this `ambiguous statement`, and `How fast can a_n grow?` is not itself a theorem. The precise remaining question is whether `limsup a_n^(1/2^n) > 1` can occur. Conventions used: index from `0`, require `a n ≥ 2` so `a n - 1` is never zero, and write `limsup > 1` as a fixed `C > 1` exceeded frequently. Dropping finitely many initial terms and shifting the index do not change rationality or the `> 1` threshold.

## Lean draft

Compile-checked as a statement-only file in `mathlib-test` (Lean 4.33.1, targeted imports; exit 0 with `sorry` warnings only).

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open Filter

namespace Maths.Erdos265

/-- Both reciprocal series converge to rational values. The sequence is
indexed from `0` and assumed `≥ 2` throughout, so the shifted series has no
zero denominator; finite initial terms do not affect rationality. -/
def RationalReciprocalSums (a : ℕ → ℕ) : Prop :=
  (∃ q : ℚ, HasSum (fun n => (1 : ℝ) / a n) q) ∧
    ∃ q : ℚ, HasSum (fun n => (1 : ℝ) / ((a n : ℝ) - 1)) q

/-- The precise remaining exponent question recorded on the source page:
can `limsup a_n ^ (1 / 2^n)` exceed `1`? Written with `∃ᶠ` to avoid
limsup boundedness conventions. STATEMENT ONLY (`sorry`). -/
theorem erdos_265_exponent_question :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 2 ≤ a n) ∧ RationalReciprocalSums a ∧
      ∃ C : ℝ, 1 < C ∧ ∃ᶠ n : ℕ in atTop,
        C < (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) := by
  sorry

end Maths.Erdos265
```

# Erdős Problem 122 — shifted values `n + f(n)` in short intervals

- Corpus id: `erdos-122`
- Source: https://www.erdosproblems.com/122
- Metadata: open, unformalized, prize: no; tags: number theory; five forum posts recorded in metadata.

## Precise restatement

The source asks: for which number-theoretic functions `f` does the following hold?

For every comparison function `F` with `F(n) / f(n) → 0` for almost all `n`, the ratio

`#{ n ∈ ℕ : n + f(n) ∈ (x, x + F(x)) } / F(x)`

is arbitrarily large for infinitely many `x` (equivalently, its limsup as `x → ∞` is `∞`).

Erdős’s context restricts attention to slowly growing `f`, described as growing slower than `(log n)^(1-c)` for some `c > 0`. The source reports the property is known for `τ(n)` and `ω(n)`, and is expected to fail for `φ(n)` and `σ(n)`.

Two interpretation points matter for formalization:

- “For almost all `n`” is read in the number-theoretic density-one sense.
- The displayed source phrase “infinitely many `x` such that … `→ ∞`” is formalized as unboundedness along a subsequence, i.e. for every `M`, frequently `M < ratio(x)`.

## Lean draft (UNVERIFIED)

```lean
import Mathlib

open Filter

namespace Erdos122

/-- Density-one convergence to `0` for a real sequence indexed by positive integers. -/
def AlmostAllTendstoZero (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter fun n => ε ≤ |g n|).card : ℝ) / N)
      atTop (nhds 0)

/-- Number of `n` with `n + f n` in the interval `(x, x + F x)`. -/
noncomputable def shiftCount (f F : ℕ → ℝ) (x : ℕ) : ℕ :=
  {n : ℕ | (x : ℝ) < n + f n ∧ n + f n < x + F x}.ncard

/-- Slow growth in Erdős’s sense, with one concrete little-o reading. -/
def Slow (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    (fun n : ℕ => f n) =o[atTop] (fun n : ℕ => (Real.log n) ^ (1 - c))

/-- The property whose classification is asked for in Erdős Problem 122. -/
def Erdos122Property (f : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < f n) ∧
  ∀ F : ℕ → ℝ,
    (∀ᶠ x in atTop, 0 < F x) →
    AlmostAllTendstoZero (fun n => F n / f n) →
    ∀ M : ℝ, ∃ᶠ x in atTop, M < (shiftCount f F x : ℝ) / F x

/-- Classification target: divisor-count function. UNVERIFIED. -/
theorem erdos_122.tau :
    Erdos122Property (fun n : ℕ => (Nat.divisors n).card) := by
  sorry

/-- Classification target: distinct prime-factor count. UNVERIFIED. -/
theorem erdos_122.omega :
    Erdos122Property (fun n : ℕ => n.primeFactors.card) := by
  sorry

/-- Expected negative classification target: Euler totient. UNVERIFIED. -/
theorem erdos_122.phi :
    ¬ Erdos122Property (fun n : ℕ => Nat.totient n) := by
  sorry

/-- Expected negative classification target: sum-of-divisors function. UNVERIFIED. -/
theorem erdos_122.sigma :
    ¬ Erdos122Property (fun n : ℕ => Nat.ArithmeticFunction.sigma 1 n) := by
  sorry

end Erdos122
```

## Statability assessment

**Verdict: statable only after fixing analytic-number-theory conventions; classification form needs care.**

- Mathlib has the filter/asymptotic machinery, `Nat.totient`, prime factors, divisors, and arithmetic functions needed for the example targets.
- The density-one “almost all” predicate is not a single Mathlib primitive for this exact use; the draft defines it explicitly. A production version should prove it agrees with the intended normal-order/density formulation.
- `shiftCount` uses `Set.ncard`; under eventual positivity of `f`, the counted set is finite because `n + f n ≥ n`, but that finiteness lemma must be proved before the count is mathematically safe.
- The source problem is a classification question (“for which `f`?”), so the honest formalization is a predicate `Erdos122Property f` plus positive/negative targets for named functions, rather than one theorem.
- The slow-growth side condition is ambiguous in the source summary; the draft gives one little-o reading and flags it for source-checking against Erdős’s original formulation.
- Proof realism: statement formalization is feasible with convention work; the classification itself is research-level analytic number theory.

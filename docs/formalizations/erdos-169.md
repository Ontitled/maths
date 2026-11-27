# Erdős Problem 169 — reciprocal sums over progression-free sets

- Corpus id: `erdos-169`
- Source: https://www.erdosproblems.com/169
- Metadata: open, unformalized, prize: no; tags: additive combinatorics, arithmetic progressions; OEIS: A005346; eight forum posts recorded in metadata.

## Precise restatement

For `k ≥ 3`, define `f(k)` as the supremum of

`∑_{n ∈ A} 1 / n`

over all sets `A` of positive integers containing no `k`-term arithmetic progression. Estimate `f(k)`.

The specific question formalized below is whether

`f(k) / log W(k) → ∞` as `k → ∞`,

where `W(k)` is the two-colour van der Waerden number.

The reciprocal sum is naturally an extended nonnegative real supremum: before finiteness theorems are invoked, `f(k)` should be allowed to be `∞`. The ratio question is therefore stated in `ℝ≥0∞`.

## Lean draft (UNVERIFIED)

```lean
import FormalConjectures.ErdosProblems.«138»

open Filter
open scoped ENNReal

namespace Erdos169

/-- Reciprocal sum over a set of positive integers, in `ℝ≥0∞`. -/
noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

/-- `f(k)`: supremum of reciprocal sums over positive `k`-AP-free sets. -/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ A : Set ℕ, ⨆ _ : A.IsAPOfLengthFree k, ⨆ _ : ∀ n ∈ A, 0 < n, reciprocalSum A

/-- Erdős Problem 169 ratio question. UNVERIFIED. -/
theorem erdos_169 :
    Tendsto
      (fun k : ℕ => f k / ENNReal.ofReal (Real.log (Erdos138.W k)))
      atTop atTop := by
  sorry

end Erdos169
```

## Statability assessment

**Verdict: statable cleanly with existing AP and van der Waerden infrastructure.**

- FormalConjectures already has `Set.IsAPOfLengthFree` and, in Erdős 138, a two-colour van der Waerden number `Erdos138.W`.
- Using `ℝ≥0∞` avoids presupposing finiteness of `f(k)` in the definition. A real-valued version can be introduced after proving `f k < ∞` for the relevant `k`.
- The positivity side condition `∀ n ∈ A, 0 < n` is essential: without it, `0 ∈ A` would make the reciprocal term infinite in `ℝ≥0∞`.
- The main statement-checking task is confirming that `Set.IsAPOfLengthFree k` matches the source’s “no `k`-term arithmetic progression” convention, especially nontriviality/positive difference conventions.
- Proof realism: the ratio limit is open research; formalizing the statement is realistic, proving it is not a near-term agent target.

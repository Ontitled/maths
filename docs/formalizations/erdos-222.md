# Erdős 222 — formalization draft

Corpus ID: `erdos-222`. Metadata: status open, formalized no, prize no, tags number theory / squares; OEIS A001481, A256435.

## Source statement (erdosproblems.com)

Let $n_1 < n_2 < \cdots$ be the sequence of integers which are the sum of two squares. Explore the behaviour of (i.e. find good upper and lower bounds for) the consecutive differences $n_{k+1} - n_k$.

Known bounds on the page: $n_{k+1} - n_k \ll n_k^{1/4}$ (Bambah–Chowla); $\limsup (n_{k+1}-n_k)/\log n_k \ge 1/4$ (Richards), with the constant since improved to $0.868\ldots$

## Precise restatement

Let $n_k$ enumerate the nonnegative integers representable as $a^2+b^2$ in increasing order, and let $g_k = n_{k+1} - n_k$. The problem asks for the true order of $g_k$: currently $g_k = O(n_k^{1/4})$ above and $g_k \ge (0.868\ldots + o(1)) \log n_k$ infinitely often below.

## Lean statement draft

Compile-checked in `mathlib-test/Erdos222.lean` (exit 0; `sorry` warnings only). STATEMENT ONLY.

```lean
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup

open Filter

namespace Maths.Erdos222

/-- `n` is a sum of two squares (of natural numbers; includes `0`). -/
def IsSumTwoSquares (n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- The increasing enumeration `n_k` of sums of two squares. Infinitude of
the set (it contains every square) is a lemma owed for `Nat.nth` API use. -/
noncomputable def seq (k : ℕ) : ℕ := by
  classical
  exact Nat.nth IsSumTwoSquares k

/-- Consecutive gap `n_{k+1} - n_k`. -/
noncomputable def gap (k : ℕ) : ℕ := seq (k + 1) - seq k

/-- Bambah–Chowla upper bound target (known): gaps are `O(n_k^{1/4})`.
STATEMENT ONLY (`sorry`). -/
theorem erdos_222_upper :
    ∃ C : ℝ, ∀ᶠ k in atTop, (gap k : ℝ) ≤ C * (seq k : ℝ) ^ (1 / 4 : ℝ) := by
  sorry

/-- Richards lower bound target (known, since improved): the limsup of
`gap / log n_k` is at least `1/4`. STATEMENT ONLY (`sorry`). -/
theorem erdos_222_lower :
    (1 / 4 : ℝ) ≤ Filter.limsup (fun k => (gap k : ℝ) / Real.log (seq k)) atTop := by
  sorry

end Maths.Erdos222
```

## Assessment

- **Statability:** The sequence and gap function are statable now via `Nat.nth` over `IsSumTwoSquares`; the known upper/lower bounds are theorem-shaped targets using `Real.log`, `rpow`, and `Filter.limsup`.
- **Lemmas owed:** infinitude of sums of two squares (every square qualifies) for the `Nat.nth` API; `seq` strictly monotone and eventually `> 1` so the `log` quotient is meaningful (early terms with `seq k ≤ 1` are junk values that do not affect the limsup).
- **Conventions:** `0` is included as a sum of two squares (matching OEIS A001481); dropping it shifts indices and does not affect either bound. The upper bound is stated eventually (`∀ᶠ`) to absorb small cases.
- **Corpus handling:** Store as definition plus bound targets; "explore the behaviour" is open-ended, and the exact gap order is open.
- **Proof realism:** The stated bounds are known theorems but hard analytic number theory to formalize; improving them is research-level.

# Erdős 176 — formalization draft

Corpus ID: `erdos-176`. Metadata: status open, formalized no, prize no, tags additive combinatorics / arithmetic progressions / discrepancy.

## Source statement (erdosproblems.com)

Let $N(k,\ell)$ be the minimal $N$ such that for any $f : \{1,\ldots,N\} \to \{-1,1\}$ there must exist a $k$-term arithmetic progression $P$ such that $|\sum_{n \in P} f(n)| \geq \ell$. Find good upper bounds for $N(k,\ell)$. Is it true that for any $c>0$ there exists some $C>1$ such that $N(k,ck) \leq C^k$? What about $N(k,2) \leq C^k$, or $N(k,\sqrt k) \leq C^k$?

## Precise restatement

$N(k,\ell)$ is finite only for $\ell \le k$ (a $k$-term sum of signs has absolute value at most $k$, with the parity of $k$); $N(k,k)$ is the two-colour van der Waerden number. The three displayed questions become: (i) for every $0 < c \le 1$ there is $C>1$ with $N(k,\lceil ck\rceil) \le C^k$ for all $k$; (ii) there is $C>1$ with $N(k,2) \le C^k$ for all $k \ge 2$; (iii) there is $C>1$ with $N(k,\lceil\sqrt k\rceil) \le C^k$ for all $k$. The request for "good upper bounds" is open-ended and is not itself a theorem.

## Lean statement draft

Compile-checked in `mathlib-test/Erdos176.lean` (exit 0; `sorry` warnings only). STATEMENT ONLY.

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Defs

open Finset

namespace Maths.Erdos176

/-- A `k`-term arithmetic progression inside `{1, ..., N}` with positive
common difference. -/
def IsAP (P : Finset ℕ) (k N : ℕ) : Prop :=
  ∃ a d, 0 < d ∧ P = (Finset.range k).image (fun i => a + i * d) ∧
    P ⊆ Finset.Icc 1 N

/-- Every signing of `{1, ..., N}` has a `k`-term AP whose sum has absolute
value at least `l`. -/
def HasLargeAP (N k l : ℕ) : Prop :=
  ∀ f : ℕ -> ℤ, (∀ n ∈ Finset.Icc 1 N, f n = 1 ∨ f n = -1) ->
    ∃ P, IsAP P k N ∧ (l : ℤ) ≤ |∑ n ∈ P, f n|

/-- `N(k, l)` as printed. Finiteness for `l ≤ k` (van der Waerden) is a lemma
owed before this `sInf` is a genuine minimum. -/
noncomputable def Nkl (k l : ℕ) : ℕ := sInf {N | HasLargeAP N k l}

/-- Erdős 176, `N(k, c k) ≤ C^k` question, with `c k` rounded up to an integer
threshold and `c ≤ 1` (for `c > 1` no finite `N(k, c k)` exists).
STATEMENT ONLY (`sorry`). -/
theorem erdos_176_ck :
    ∀ c : ℝ, 0 < c -> c ≤ 1 -> ∃ C : ℝ, 1 < C ∧
      ∀ k, 1 ≤ k -> (Nkl k ⌈c * k⌉₊ : ℝ) ≤ C ^ k := by
  sorry

/-- Erdős 176, `N(k, 2) ≤ C^k` question. STATEMENT ONLY (`sorry`). -/
theorem erdos_176_two :
    ∃ C : ℝ, 1 < C ∧ ∀ k, 2 ≤ k -> (Nkl k 2 : ℝ) ≤ C ^ k := by
  sorry

/-- Erdős 176, `N(k, √k) ≤ C^k` question, threshold rounded up.
STATEMENT ONLY (`sorry`). -/
theorem erdos_176_sqrt :
    ∃ C : ℝ, 1 < C ∧ ∀ k, 1 ≤ k -> (Nkl k ⌈Real.sqrt k⌉₊ : ℝ) ≤ C ^ k := by
  sorry

end Maths.Erdos176
```

## Assessment

- **Statability:** Statable after conventions are pinned (below). APs are finset images `a + i*d` with `d > 0`; signings are functions `ℕ -> ℤ` constrained on `Icc 1 N`.
- **Conventions fixed in the draft:** real thresholds `ck` and `√k` are rounded **up** to integer thresholds (`⌈c*k⌉₊`, `⌈√k⌉₊`), since `|sum| ≥ x` for integer sums is `|sum| ≥ ⌈x⌉`; the `ck` question is restricted to `c ≤ 1` because no finite `N(k, ck)` exists for `c > 1`. The source's "any `c > 0`" must be read with this restriction.
- **Lemmas owed:** finiteness of `N(k, l)` for `l ≤ k` (bridge from Mathlib's van der Waerden theorem: a monochromatic `k`-AP has `|sum| = k ≥ l`), before the `sInf` definition is a genuine minimum; monotonicity of `HasLargeAP` in `N`.
- **Proof realism:** The exponential-bound questions are research-level (the `c = 1` case is the van der Waerden growth question). Statement ready after the convention note.

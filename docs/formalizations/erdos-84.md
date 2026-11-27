# Erdős Problem 84 — possible cycle-length sets

- Corpus id: `erdos-84`
- Source: https://www.erdosproblems.com/84
- Metadata: open, unformalized, prize: no; tags: graph theory, cycles; OEIS: A399654; one forum proof claim recorded in metadata.

## Precise restatement

For a graph `G` on `n` vertices, its cycle set is

`{ ℓ ∈ {3, …, n} : G contains a cycle of length ℓ }`.

Let `f(n)` be the number of subsets of `{3, …, n}` that occur as the cycle set of some graph on `n` vertices.

The two assertions are:

1. `f(n) = o(2^n)` as `n → ∞`.
2. `f(n) / 2^(n/2) → ∞` as `n → ∞`.

The source notes that assertion 1 was proved by Verstraëte and later improved by Nenadov; assertion 2 is the remaining open strengthening in the problem as recorded.

## Lean draft (UNVERIFIED)

```lean
import Mathlib

open Asymptotics Filter SimpleGraph

namespace Erdos84

/-- The set of cycle lengths occurring in `G`. -/
def cycleLengths {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ :=
  {ℓ | ∃ v : Fin n, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = ℓ}

/-- The number of cycle-length sets realized by graphs on `n` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  (Set.range fun G : SimpleGraph (Fin n) => cycleLengths G).ncard

/-- Erdős Problem 84, first assertion. UNVERIFIED. -/
theorem erdos_84.littleO :
    (fun n : ℕ => (f n : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) := by
  sorry

/-- Erdős Problem 84, second assertion. UNVERIFIED. -/
theorem erdos_84.div_sqrt_tendsto :
    Tendsto (fun n : ℕ => (f n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)) atTop atTop := by
  sorry

end Erdos84
```

## Statability assessment

**Verdict: statable cleanly; proof is research-level extremal graph theory.**

- Mathlib has `SimpleGraph.Walk.IsCycle` and `Walk.length`, matching the cycle-length definition used in nearby FormalConjectures files.
- The definition of `f` as the cardinality of the range of `cycleLengths` avoids choosing a decidable presentation of “has a cycle of length `ℓ`”.
- A complete formalization should add lemmas showing `cycleLengths G ⊆ Set.Icc 3 n` for `G : SimpleGraph (Fin n)` and finiteness of the range; these are routine but not part of the statement draft.
- The asymptotic statements are directly expressible with Mathlib’s `Asymptotics.IsLittleO` and `Filter.Tendsto`.
- Proof realism: assertion 1 is a known theorem but a substantial formalization project; assertion 2 is open. Neither is a near-term agent proof target.

# Erdős 132 — formalization draft

Corpus ID: `erdos-132`. Metadata: status open, formalized no, prize $100, tag distances.

## Source statement (erdosproblems.com)

Let $A \subset \mathbb{R}^2$ be a set of $n$ points. Must there be two distances which occur at least once but between at most $n$ pairs of points? Must the number of such distances $\to \infty$ as $n \to \infty$?

Context on the page: the largest distance occurs at most $n$ times (Hopf–Pannwitz); Erdős believed the answer to the first question is yes for $n \ge 5$ (false for $n=4$); proved for $n=5,6$ and for convex position.

## Precise restatement

For a finite $A \subset \mathbb{R}^2$ with $|A| = n$, call a distance $d$ *rare* if the number of unordered pairs $\{p,q\} \subset A$ with $|p-q| = d$ lies between $1$ and $n$ inclusive. (1) For every $n \ge 5$ and every $A$ with $|A|=n$, there are at least two rare distances. (2) The number of rare distances tends to infinity with $n$, uniformly over $A$: for every $C$ there is $N$ such that every $A$ with $|A| \ge N$ has at least $C$ rare distances.

## Lean statement draft

Compile-checked in `mathlib-test/Erdos132.lean` (exit 0; `sorry` warnings only). STATEMENT ONLY.

```lean
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Data.Finset.Card

open Finset

namespace Maths.Erdos132

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Ordered pairs at distance `d`; twice the unordered multiplicity. -/
noncomputable def orderedPairCount (A : Finset Point) (d : ℝ) : ℕ := by
  classical
  exact ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ dist p.1 p.2 = d)).card

/-- Unordered pair multiplicity of distance `d`. The ordered count is even;
that lemma is owed before this division is used in proofs. -/
noncomputable def multiplicity (A : Finset Point) (d : ℝ) : ℕ := orderedPairCount A d / 2

/-- Distances occurring at least once and at most `|A|` times. -/
noncomputable def rareDistances (A : Finset Point) : Finset ℝ :=
  ((A ×ˢ A).image (fun p => dist p.1 p.2)).filter
    (fun d => 1 ≤ multiplicity A d ∧ multiplicity A d ≤ A.card)

noncomputable def rareCount (A : Finset Point) : ℕ := (rareDistances A).card

/-- Erdős 132, first question. STATEMENT ONLY (`sorry`). -/
theorem erdos_132_two_rare :
    ∀ A : Finset Point, 5 ≤ A.card -> 2 ≤ rareCount A := by
  sorry

/-- Erdős 132, second question: the number of rare distances is unbounded
as the number of points grows. STATEMENT ONLY (`sorry`). -/
theorem erdos_132_unbounded :
    ∀ C, ∃ N, ∀ n ≥ N, ∀ A : Finset Point, A.card = n -> C ≤ rareCount A := by
  sorry

end Maths.Erdos132
```

## Assessment

- **Statability:** Statable cleanly. Points are `EuclideanSpace ℝ (Fin 2)`; rare distances are a filtered finset image.
- **Lemmas owed:** `orderedPairCount A d` is even (pairing `(p,q)` with `(q,p)`), justifying the division by 2 in `multiplicity`. The unboundedness form used here avoids defining a minimum over all `A`; equivalence with `min rareCount → ∞` needs a nonemptiness lemma for point sets of each cardinality.
- **Conventions:** unordered pairs (via ordered count / 2); first question restricted to `n ≥ 5` as on the source page.
- **Proof realism:** Research-level combinatorial geometry; statement is ready to graduate.

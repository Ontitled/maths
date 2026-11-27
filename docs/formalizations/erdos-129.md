# Erdős 129 — formalization draft

Corpus ID: `erdos-129`. Metadata (`erdosproblems-src/data/problems.yaml`): status open, formalized no, prize no, tags graph theory / Ramsey theory, comment "ambiguous statement".

## Source statement (erdosproblems.com)

Let $R(n;k,r)$ be the smallest $N$ such that if the edges of $K_N$ are $r$-coloured then there is a set of $n$ vertices which does not contain a copy of $K_k$ in at least one of the $r$ colours. Prove that there is a constant $C=C(r)>1$ such that $R(n;3,r) < C^{\sqrt n}$.

The same page records that the problem as written is disproved: a random red/blue colouring gives $R(n;3,2) \geq C^n$ for some absolute $C>1$ (every $n$-set contains many edge-disjoint triangles, so with positive probability every $n$-set contains a red and a blue triangle once $N \le C^n$). The page's OPEN label refers to Erdős's intended problem, which the source cannot identify.

## Precise restatement

For $r \ge 2$, let $R(n;3,r)$ be the least $N$ such that every $r$-colouring of $E(K_N)$ admits an $n$-subset $S$ and a colour $c$ with no monochromatic $K_3$ of colour $c$ inside $S$. The printed claim is $\exists C(r)>1\ \forall n,\ R(n;3,r) < C^{\sqrt n}$. As written this is false: the random-colouring lower bound is exponential in $n$, not in $\sqrt n$.

## Lean statement draft

Compile-checked in `mathlib-test/Erdos129.lean` (exit 0; `sorry` warning only). STATEMENT ONLY.

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset

namespace Maths.Erdos129

/-- An `r`-colouring of the edges of `K_N`, represented by a symmetric
off-diagonal colour function on `Fin N`. Diagonal values are irrelevant. -/
def IsEdgeColouring {N r : ℕ} (colour : Fin N -> Fin N -> Fin r) : Prop :=
  ∀ i j, i ≠ j -> colour i j = colour j i

/-- `S` contains a `k`-clique all of whose edges have colour `c`. -/
def HasColourClique {N r : ℕ} (colour : Fin N -> Fin N -> Fin r)
    (S : Finset (Fin N)) (k : ℕ) (c : Fin r) : Prop :=
  ∃ T ⊆ S, T.card = k ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j -> colour i j = c

/-- Every `r`-colouring of `K_N` has an `n`-set missing a `K_k` in some colour. -/
def RamseyProperty (n k r N : ℕ) : Prop :=
  ∀ colour : Fin N -> Fin N -> Fin r, IsEdgeColouring colour ->
    ∃ S : Finset (Fin N), S.card = n ∧ ∃ c : Fin r, ¬ HasColourClique colour S k c

/-- `R n k r` as printed: least `N` with the Ramsey property. Existence and
upward monotonicity are lemmas owed before this `sInf` is a genuine minimum. -/
noncomputable def R (n k r : ℕ) : ℕ := sInf {N | RamseyProperty n k r N}

/-- Erdős 129 as written on erdosproblems.com. STATEMENT ONLY (`sorry`).
The printed claim is false as written; see the batch report. -/
theorem erdos_129_as_written :
    ∀ r, 2 ≤ r -> ∃ C : ℝ, 1 < C ∧ ∀ n, (R n 3 r : ℝ) < C ^ Real.sqrt n := by
  sorry

end Maths.Erdos129
```

## Assessment

- **Statability:** The printed statement is statable now. Edge colourings are symmetric off-diagonal functions `Fin N -> Fin N -> Fin r`; `HasColourClique` and `RamseyProperty` are elementary finset predicates.
- **Lemmas owed:** existence of some `N` with `RamseyProperty n k r N` and upward monotonicity in `N`, before the `sInf` definition of `R` is a genuine minimum. The `r ≥ 2` convention is recorded in the theorem (for `r = 1` the property is degenerate).
- **Corpus handling:** Do **not** graduate as an open conjecture. Store as ambiguous / false-as-written: the formalizable printed claim is disproved, and the intended Erdős problem is unidentified. A formal disproof (probabilistic method) is possible in principle but is not the open problem.
- **Proof realism:** Disproof of the printed claim: mathematically easy, Lean-hard (probabilistic counting). Intended problem: unknown.

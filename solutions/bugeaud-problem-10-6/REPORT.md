# Bugeaud Problem 10.6 — batch 4 report

Targets: the three `known_missing_proof` records from
`FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_6.lean`.
All three are labelled `research solved` in the source; none is open in the
source. One is elementary and is proved here. The other two are deep
published theorems whose proofs are out of reach of current Mathlib
infrastructure; they are reported as blocked, with reasons.

## Per-problem status

| Record | Status | Reason |
|---|---|---|
| `exists_dense_of_growth` | **proved** | Elementary run construction; Lean proof compiles, axioms clean (below). |
| `furstenberg_two_three` | blocked | Known theorem (Furstenberg 1967), but the proof needs ×2/×3-invariant-set dynamics (or invariant measures) that Mathlib does not have. |
| `boshernitzan` | blocked | Known theorem (Boshernitzan 1994), but the proof is a Hausdorff-dimension covering estimate for the exceptional set; Mathlib has `dimH` API only, none of the required estimates. |

## `exists_dense_of_growth` — proved

Statement: for every `f : ℕ → ℕ` there is a strictly increasing
`m : ℕ → ℕ` with `f n ≤ m n` for all `n`, such that
`(ξ * m n mod 1)` is dense for every irrational `ξ`.

Construction (`BugeaudProblem10_6.lean`, namespace `Bugeaud06Batch4`):

- Block `k` has length `k + 1`; `N k = ∑ i < k, (i + 1)` is its first index,
  and `block n` is the block containing `n` (`Nat.findGreatest`).
- `F k` is the maximum of `f` on block `k`; the block start `s k` is defined
  recursively by `s 0 = F 0`, `s (k+1) = max (s k + (k+1)) (F (k+1))`, so
  `F k ≤ s k` and consecutive blocks are disjoint and ordered.
- `m n = n + (s (block n) - N (block n))`. The offset is monotone in the
  block index, so `m` is strictly increasing; `m n ≥ s (block n) ≥ f n`;
  and `m (N k + j) = s k + j` for `j ≤ k`, i.e. the range of `m` contains
  arbitrarily long runs of consecutive integers.
- Density: irrational rotation is dense
  (`AddCircle.denseRange_zsmul_coe_iff`, upgraded from `ℤ` to `ℕ` multiples
  by `denseRange_zsmul_iff_nsmul`). Compactness gives a finite initial
  segment that is `ε`-dense; a long enough run of `m` then hits every
  `ε`-ball by translation invariance of the metric.

Verification: `lake env lean BugeaudProblem10_6.lean` exits 0 (Lean 4.33.1,
targeted imports, no `sorry`/`admit`), and

```
'Bugeaud06Batch4.exists_dense_of_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`. The record can move from `known_missing_proof` to `solved`.

## `furstenberg_two_three` — blocked

Furstenberg's theorem (1967): for irrational `ξ`, `{ξ 2^m 3^n}` is dense
modulo one. This is a known theorem, not open. The standard proofs go
through closed `×2, ×3`-invariant subsets of the circle (finite or
everything) or through invariant measures for the commuting expanding maps.
Mathlib has neither: there is no Furstenberg/Rudolph-type rigidity result,
no invariant-measure machinery for expanding circle maps, and the
Fourier-coefficient route additionally needs the fact that a `×2, ×3`
invariant measure arising here is Lebesgue, which is the hard content of
the theorem. A from-scratch formalization is a research-scale project, not
a batch task. The statement itself is faithful (restricting to `m, n ≥ 1`
does not affect density, by continuity of `×6`).

## `boshernitzan` — blocked

Boshernitzan's theorem (1994): for a sublacunary sequence `r`
(`r (n+1) / r n → 1`), the set of `ξ` with `(ξ r n mod 1)` not dense has
Hausdorff dimension zero. Known theorem, not open. The proof estimates the
exceptional set by covering arguments at infinitely many scales
(Boshernitzan's density-mod-1 criterion plus Hausdorff-dimension bounds).
Mathlib provides `dimH` and basic properties (e.g. countable sets have
dimension zero) but none of the covering/energy estimates the proof needs.
Blocked on missing infrastructure, not on statement fidelity. One fidelity
note for the parent: the formalized hypotheses are positivity, unbounded
range, and `r (n+1) / r n → 1`, with no monotonicity assumption; the
classical statement is usually phrased for increasing sublacunary
sequences, so the formalized form is at least as strong as the classical
one and should be re-checked against [Bos94] before any future proof
attempt.

## Files

- `BugeaudProblem10_6.lean` — the proved `exists_dense_of_growth`
  (self-contained; does not import FormalConjectures).
- This report.

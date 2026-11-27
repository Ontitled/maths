# A000051 — Lean verification report

## Result

**Compiles: yes.** `A000051.lean` checks with exit 0 under Lean 4.33.1
(`lake env lean`, targeted imports only) and contains no `sorry`.

Axiom check:

```
'Maths.OEIS.A000051.permanent_M' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx` — only the standard axioms. The record
`oeis-a000051-2-1e9c27dc81ad` can move from `known_missing_proof` to `solved`.

## Statement

For `n ≥ 0`, with `N = n + 1`, Luschny's matrix `M` (`M i j = 1` if
`j ≥ i - 1`, else `0`, except `M 0 (N-1) = 2`) satisfies
`permanent M = 2^n + 1`. In Lean: `permanent_M (n : ℕ) : (M n).permanent = 2^n + 1`,
using Mathlib's `Matrix.permanent`.

## Proof outline

- `B` is `M` with corner entry `1`. A permutation contributes to
  `permanent B` iff `σ i ≤ i + 1` for all `i` (the `Adm` finset).
- Group admissible permutations by `j = σ (last)`. The fiber over `j`
  bijects with `Adm j`: restrict to the first `j` indices, and extend by
  the forced tail `σ i = i + 1` for `j ≤ i < N` (descending forcing,
  proved by an initial-segment cardinality argument).
- Hence `#Adm (N+1) = Σ_j #Adm j`, giving `#Adm (n+1) = 2^n` by strong
  induction, so `permanent B = 2^n`.
- `M` differs from `B` only at `(0, last)`, so
  `permanent M = permanent B + #{σ admissible : σ last = 0} = 2^n + 1`,
  the corner fiber being the `j = 0` case of the same bijection.

## Files

- `A000051.lean` — complete proof (no `sorry`)
- Verification: copy with `#print axioms Maths.OEIS.A000051.permanent_M`
  appended compiles with the axiom output above.

## Blockers

None. Minor warnings only (unused simp argument, deprecated `push_neg`).

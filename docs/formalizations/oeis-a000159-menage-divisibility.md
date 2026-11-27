# OEIS A000159 — ménage-type divisibility

Corpus ID: `oeis-a000159-2-f1364a2d3ffc`

OEIS statement (Mark van Hoeij, Jun 2019): `a(n) + 2·a(n+p) + a(n+2p)` is
divisible by `p` for any prime `p` except `3`, where
`a(n) = A058087(n, n-3)` is a diagonal of the ménage hit-polynomial triangle.

## Precise restatement

For `n ≥ 3` (the sequence's offset) and every prime `p ≠ 3`:
`p ∣ a(n) + 2·a(n+p) + a(n+2p)`, where `a(n)` is the coefficient of `t³` in
the Kaplansky–Riordan polynomial
`U_n(t) = ∑_{k=0}^n c(n,k)·(t-1)^k` with
`c(n,k) = (2n/(2n-k))·C(2n-k,k)·(n-k)!`, i.e.
`a(n) = ∑_{k=3}^n (-1)^(k-3)·C(k,3)·c(n,k)`.

The `p ≠ 3` exception is genuine: at `p = 3` the sum is `1 mod 3` already
for `n = 4`. Computational check: the divisibility holds for `3 ≤ n ≤ 39`
and all primes `p ≤ 50`, `p ≠ 3`, and the defining sum reproduces the OEIS
values `2, 8, 20, 152, 994, …`.

## Lean draft

`A000159.lean` in this directory defines `menageCoeff` (with natural
division, exact for `k ≤ n` since `(2n/(2n-k))·C(2n-k,k)` counts cycle
matchings) and `a159` as the alternating sum above over `ℤ`. The statement
file compiles (exit 0) with the proof left as `sorry`.

## Assessment

- **Statable cleanly?** Yes, self-contained via the coefficient sum. A
  bridge lemma identifying `a159` with the polynomial-coefficient definition
  of `A058087(n, n-3)` (and exactness of the `menageCoeff` division) is
  still owed if the corpus wants the OEIS-faithful definition.
- **Proof realism:** moderate. The expression is `(1 + S^p)² a(n)` for the
  shift `S`, so an antiperiodicity congruence `a(n+p) ≡ -a(n) (mod p)` for
  `p ≠ 3` would finish it; such congruences for factorial/binomial sums are
  typically proved with Lucas' theorem and factorial periodicity mod `p`.
  This is a substantial but plausible formalization, in line with the
  sibling A000033 conjecture.

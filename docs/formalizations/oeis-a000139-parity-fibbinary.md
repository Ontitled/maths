# OEIS A000139 — parity characterization (PROVED)

Corpus ID: `oeis-a000139-1-b350bcd27e0c`

OEIS statement (Peter Bala, Jul 2025): for
`a(n) = 2·(3n)! / ((2n+1)!·(n+1)!)`, `a(n)` is odd iff `n` is a term of
A022341, the odd Fibbinary numbers.

## Precise restatement

`a(n)` is odd if and only if `n` is odd and its binary expansion has no two
consecutive `1`s (equivalently `n & (n >> 1) = 0`). A022341 is exactly the
set of odd Fibbinary numbers, so this matches the OEIS formulation.

## Proof

Let `s₂(m)` be the binary digit sum. By Legendre's formula
`v₂(m!) = m - s₂(m)`, and integrality of `a(n)` (via the binomial identity
`a(n) = 2·C(3n,n) - 8·C(3n,n-1) + C(3n,n+1)`), one gets

`v₂(a(n)) = s₂(n) + s₂(n+1) - s₂(3n)`.

So `a(n)` is odd iff `s₂(3n) = s₂(n) + s₂(n+1)`. The digit-sum
characterization is proved by binary induction (cases `n = 2m`, `n = 2m+1`,
then on `m`):

- `s₂(3n) = 2·s₂(n)` iff `n` has no two consecutive binary `1`s (no carries
  when adding `n + 2n`);
- `s₂(3n) = s₂(n) + s₂(n+1)` iff additionally `n` is odd (for even `n` the
  right side exceeds the left by the subadditivity bound `s₂(3n) ≤ 2·s₂(n)`).

Computational cross-check: parity matches the Fibbinary criterion for all
`n ≤ 5000`.

## Lean proof

`A000139.lean` in this directory contains the complete proof
(`a139_odd_iff`), with no `sorry`. It compiles with exit 0, and
`#print axioms Maths.OEIS.A000139.a139_odd_iff` reports only the standard
axioms `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.

## Assessment

- **Statable cleanly?** Yes; the statement is proved.
- **Recommendation:** the corpus record can move from `needs_statement` to
  `solved` once the parent pushes the proof (e.g. under `solutions/a000139/`).

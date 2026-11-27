# OEIS A000166 — perfect powers among subfactorials

Corpus ID: `oeis-a000166-1-bfb168871b46`

OEIS statement (Zhi-Wei Sun, Jan 2025): for `n > 2`, `a(n)` is a perfect power
only for `n = 4`, with `a(4) = 3^2`; verified for `n ≤ 1000`. Here `a(n)` is
the subfactorial (derangement number).

## Precise restatement

For every `n > 2`: `!n` is a perfect power (i.e. `!n = x^m` for some
`x ≥ 2`, `m ≥ 2`) if and only if `n = 4`.

Edge cases: the `n > 2` restriction excludes `a(0) = 1` and `a(2) = 1`
(under the `x ≥ 2` convention `1` is not a perfect power anyway) and
`a(1) = 0`. The converse direction is the single computation `!4 = 9 = 3^2`.

## Lean draft

`A000166.lean` in this directory. It uses Mathlib's `numDerangements`
(`Mathlib.Combinatorics.Derangements.Finite`), which is already proved to
count derangements (`card_derangements_eq_numDerangements`), so no bridge
lemma is needed. The statement file compiles (exit 0) with the proof left as
`sorry`, as intended for a statement-only draft.

## Assessment

- **Statable cleanly?** Yes. `numDerangements` and an explicit
  `IsPerfectPower` predicate suffice; no missing definitions.
- **Proof realism:** very low. Perfect powers in the subfactorial recurrence
  `a(n) = n·a(n-1) + (-1)^n` are an exponential-Diophantine problem; there is
  no known elementary route, and the conjecture is open (verified only to
  `n ≤ 1000`). Realistic agent work: computational verification ranges and
  congruence obstructions for specific `n` families, not a full proof.

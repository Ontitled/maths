# OEIS computation batch 3

Four high-confidence OEIS conjecture candidates were restated precisely and
tested with exact Python computations. No counterexamples were found in the
ranges below; these are verifications in range, not proofs.

## A000108 — Catalan polynomial irreducibility

- Corpus ID: `oeis-a000108-3-54116ab7ca29`
- Restatement: for every positive integer `n`, the polynomial
  `sum_{k=0}^n C(k) x^k`, where `C(k)` is the Catalan number, is irreducible
  over the rationals.
- Method: exact finite-field factor-degree certificates (a rational factor
  degree must be a submultiset sum of the factor degrees modulo `p` for
  `p` not dividing the leading coefficient), with exact factorisation over
  QQ as fallback.
- Result: holds for `1 <= n <= 200`; every case was settled by a
  finite-field degree certificate (no QQ fallback needed). Runtime 309 s.
- Script: `check_a000108_catalan_polynomial.py`

## A000110 — Bell numbers are never perfect powers

- Corpus ID: `oeis-a000110-2-b8efafc1de9d`
- Restatement: no Bell number `B_n` has the form `x^m` with `x > 1`, `m > 1`.
- Method: exact Bell-triangle generation and SymPy's exact `perfect_power`
  test for every `0 <= n <= 5000` (`B_5000` has 41,670 bits).
- Result: holds in range; no perfect powers found.
- Script: `check_a000110_bell_perfect_powers.py`

## A000166 — subfactorial perfect powers

- Corpus ID: `oeis-a000166-1-bfb168871b46`
- Restatement: for `n > 2`, the subfactorial `!n` is a perfect power only
  for `n = 4`, where `!4 = 9 = 3^2`.
- Method: exact recurrence `!n = (n-1)(!(n-1) + !(n-2))` and SymPy's exact
  `perfect_power` test for `3 <= n <= 5000` (`!5000` has 54,232 bits).
- Result: holds in range; the only perfect power found is `!4 = 3^2`.
- Script: `check_a000166_subfactorial_perfect_powers.py`

## A000139 — parity and odd Fibbinary numbers

- Corpus ID: `oeis-a000139-1-b350bcd27e0c`
- Restatement: `a(n) = 2(3n)! / ((2n+1)!(n+1)!)` is odd iff `n` is a term
  of A022341.
- Pattern identified: A022341 is the odd Fibbinary numbers — `n` odd with
  no adjacent 1 bits in binary, i.e. `(n & (n >> 1)) == 0`.
- Method: Legendre's formula gives the exact valuation
  `v2(a(n)) = s2(n) + s2(n+1) - s2(3n)`; `a(n)` is odd iff this is 0. The
  formula was checked against exact factorials for `0 <= n <= 200` and
  against all 55 listed A022341 terms (max 681).
- Result: holds for `0 <= n <= 10,000,000`; 39,603 odd values in range; no
  mismatches.
- Script: `check_a000139_parity.py`

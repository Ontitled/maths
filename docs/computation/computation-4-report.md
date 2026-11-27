# OEIS computation batch 4

Four conjecture candidates tested. One is **disproved** (A000215), one is
already marked proved in OEIS and corroborated here (A000195), and two hold
in the tested ranges (A000172, A000217).

## A000215 — Fermat phi criterion: **DISPROVED**

Conjecture (Cloitre): a Fermat number `F` is prime iff `phi(F-2) = (F-1)/2`.

**The criterion characterizes the wrong thing.** With `F_n = 2^(2^n) + 1`:

- `F_n - 2 = prod_{i<n} F_i`, and the Fermat numbers are pairwise coprime.
- Hence `phi(F_n - 2) = prod_{i<n} phi(F_i) <= prod_{i<n} (F_i - 1)
  = 2^(2^n - 1) = (F_n - 1)/2`, with equality iff `phi(F_i) = F_i - 1` for
  every `i < n`, i.e. iff `F_0, ..., F_{n-1}` are **all prime**.

So the criterion holds iff all *previous* Fermat numbers are prime — it
says nothing about `F_n` itself. Since `F_0..F_4` are prime and
`F_5 = 4294967297 = 641 * 6700417` is composite, the criterion holds
exactly for `n <= 5`. At `n = 5` the criterion holds
(`phi(F_5 - 2) = 2147483648 = (F_5 - 1)/2`) but `F_5` is composite, so the
`<=` direction is false. The OEIS entry itself now records this
disproof (Fried, Oct 2025). Script verifies the product identity and phi
values for `n <= 6`.

## A000172 — Franel numbers mod n^3

Conjecture (Detlefs): `a(n) == 2 (mod n^3)` iff `n` is prime, where
`a(n) = sum_k C(n,k)^3`. (Literal reading needs `n >= 2`: mod 1 everything
is congruent.)

- Prime direction is a theorem: `p | C(p,k)` for `0 < k < p`, so each
  interior cube is divisible by `p^3` and `a(p) == 2 (mod p^3)`.
- Computation (exact recurrence, `n <= 200000`): no prime failures, **no
  composite counterexamples**. Stronger: no composite `n <= 200000` passes
  even modulo `n^2`. Only 111 composites pass modulo `n` (mostly prime
  powers, plus 442).

## A000195 — floor(log n) formula

Conjecture (Shunia): `floor(log n) = floor(3 n^2 (n^(1/(3 n^2)) - 1))`.
The OEIS entry marks this proved (Hasler comment, Aug 2026).

Analysis: with `x = log n`, the RHS is `x + delta(n)` where
`delta(n) = 3n^2(exp(x/(3n^2)) - 1) - x ~ (log n)^2 / (6 n^2) > 0`.
The floors can differ only when `x` lies within `delta(n)` below an
integer `m`. An elementary bound (`delta(n) < 1/(en) <= gap` whenever
`n <= floor(e^m) - 1`) shows the only possible counterexamples are the
candidates `n_m = floor(e^m)`, and failure at `n_m` is equivalent to
`||e^m|| <=~ m^2 / (6 e^m)` — a Diophantine condition on fractional parts
of `e^m`, which is the input the OEIS proof sketch invokes.

Computation: direct sweep `n <= 2*10^6` clean; candidate test
`m <= 2000` at high precision clean. The tightest margin anywhere is at
`n = 20` (`m = 3`): gap/delta ratio `1.14036`.

## A000217 — prime between consecutive triangular numbers

Conjecture (Ianakiev): for `n > 0` there is always a prime in
`(T_n, T_{n+1})`, `T_n = n(n+1)/2`. The interval has length `n+1 ~ sqrt(2x)`
at height `x`, so this is a Legendre-strength prime-gap statement and
remains open in general.

Computation: segmented sieve to `T_{100001} = 5,000,150,001`. Every
interval for `1 <= n <= 100000` contains a prime. The largest gap to the
first prime in an interval is 241 (at `n = 93979`, interval length
93980) — prime gaps are far smaller than the interval length throughout
the tested range.

## Scripts

- `check_a000172_franel.py`
- `check_a000195_floor_log.py`
- `check_a000217_triangular_primes.py`
- `check_a000215_fermat_phi.py`

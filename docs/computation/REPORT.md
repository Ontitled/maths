# OEIS computational attacks

Scope: four high-confidence OEIS conjecture candidates from `Ontitled/maths`.
No counterexample was found in any of the four checks below.  Scripts and JSON
outputs are in this directory and `results/`.

## 1. A000001 — groups of order n

- Corpus ID: `oeis-a000001-2-9e9dab7c7650`
- Precise statement: let `a(n)` be the number of isomorphism classes of groups
  of order `n`, with OEIS's prepended convention `a(0)=0`.  The conjecture is
  `a(i) * a(j) <= a(i*j)` for all nonnegative integers `i,j`.
- Method: parsed the materialized OEIS `%S/%T/%U` terms for `n=0..93` and
  tested every pair with `i*j <= 93`.  The local b-file for A000001 is only a
  Git LFS pointer, so the check is limited to the sequence terms present in
  `~/workspace/oeisdata-src/seq/A000/A000001.seq`.
- Result: **holds in the tested range**.  626 pairs including zero cases were
  tested; among positive pairs, 333 were coprime and 106 were non-coprime.
  No counterexample.  For the nontrivial subrange `a(i)>1` and `a(j)>1`, the
  largest ratio `a(i)a(j)/a(ij)` seen was `0.4` at `(i,j)=(10,9)`.
- Proof outlook: the coprime case is elementary: if `gcd(i,j)=1`, direct
  products give an injection from pairs of groups of orders `i,j` to groups of
  order `ij`, because the subgroup of elements whose order divides `i` is
  characteristic in the direct product.  The non-coprime case is genuinely
  hard: it needs lower bounds for `a(ij)` against upper bounds for `a(i)a(j)`,
  and group enumeration is notoriously irregular.

## 2. A000033 — ménage hit coefficient congruence

- Corpus ID: `oeis-a000033-1-f6f694a47899`
- Precise statement: let `a(n)=A058087(n,n-2)`, equivalently the coefficient
  of `t^2` in the ménage hit polynomial
  `U_n(t)=sum_{k=0}^n (2n/(2n-k)) * C(2n-k,k) * (n-k)! * (t-1)^k`, for `n>=1`.
  The conjecture is that for every prime `p` and every `n>=1`,
  `a(n) + 2*a(n+p) + a(n+2p)` is divisible by `p`.
- Method: computed exact `a(n)` for `n<=10000` using the OEIS recurrence,
  verified the computed values against the 22 materialized OEIS terms, then
  tested the congruence for all primes `p<=1000` and all `n` with `n+2p<=10000`.
- Result: **holds in the tested range**.  1,527,746 congruence tests across
  168 primes produced no counterexample.
- Proof outlook: plausible by modular arithmetic from the explicit sum or the
  P-recursive recurrence, since shifting `n` by `p` interacts well with
  binomial/Frobenius congruences modulo `p`.  It is not proved here; the
  recurrence's leading coefficient can vanish modulo `p`, so a clean proof
  needs the explicit formula or a p-adic argument rather than naive modular
  recurrence division.

## 3. A000040 — primes and log-log gaps

- Corpus ID: `oeis-a000040-6-1ddbeb178c65`
- Precise statement: let `p_n` be the `n`-th prime with `p_1=2`.  The
  conjecture is `log log p_{n+1} - log log p_n < 1/n` for all `n>=1`, with
  natural logarithms.
- Method: sieved primes up to `100,000,000` and checked every consecutive
  prime pair.
- Result: **holds in the tested range**.  5,761,454 consecutive pairs were
  checked, up to `p_next=99,999,989`; no counterexample.  The largest ratio
  `(loglog p_{n+1}-loglog p_n)/(1/n)` was about `0.8354462894` at `n=4`
  (`p_n=7`, `p_{n+1}=11`).  The largest prime gap seen was 220, after
  `47,326,693`.
- Proof outlook: genuinely hard/open at prime-gap scale.  By the mean value
  theorem the left side is approximately
  `(p_{n+1}-p_n)/(p_n log p_n)`, while `1/n` is approximately
  `(log p_n)/p_n`; thus the conjecture is roughly the assertion that prime
  gaps stay below `(log p_n)^2`, a Cramér-scale statement far beyond current
  unconditional prime-gap bounds.

## 4. A000009 — distinct partitions vs all partitions

- Corpus ID: `oeis-a000009-2-26d3bdf7b8aa`
- Precise statement: let `q(n)=A000009(n)` be the number of partitions of `n`
  into distinct parts, and let `p(n)=A000041(n)` be the total number of
  partitions of `n`.  The conjecture is that for every integer `n>7`, `q(n)`
  divides none of `p(n)`, `p(n)-1`, and `p(n)+1`.
- Method: computed `p(n)` by Euler's pentagonal recurrence and `q(n)` from
  `prod_{m>=1}(1+x^m) = [sum_{k in Z} (-1)^k x^{k(3k-1)}] * [sum_{n>=0} p(n)x^n]`.
  The computed values match the materialized OEIS terms for A000009 and
  A000041.  Checked `8<=n<=200000` directly.
- Result: **holds in the tested range**.  No `n` in `8..200000` had
  `p(n) mod q(n)` equal to `0`, `1`, or `q(n)-1`.  The OEIS comment itself
  reports verification to `2*10^6`; this run is an independent check to
  `200000`.
- Proof outlook: likely hard.  A proof would need to rule out
  `p(n) ≡ 0, ±1 (mod q(n))` where the modulus `q(n)` itself grows and has
  uncontrolled prime factors.  Partition congruences modulo fixed primes do
  not immediately settle a varying-modulus divisibility statement.

## Files

- `check_a000001_groups.py`, `results/a000001.json`
- `check_a000033_menage.py`, `results/a000033.json`
- `check_a000040_primes.py`, `results/a000040.json`
- `check_a000009_partitions.py`, `results/a000009.json`

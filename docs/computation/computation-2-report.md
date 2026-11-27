# OEIS computation batch 2 — report

Four high-confidence OEIS conjectures attacked computationally. **No
counterexamples found.** One conjecture (A000051) is in fact proved by an
elementary counting argument, corroborated by computation.

## A000041 — no partition number is a perfect power (`oeis-a000041-2-b8efafc1de9d`)

**Restatement.** For all n ≥ 0, p(n) is not of the form x^m with x > 1,
m > 1 (Zhi-Wei Sun, 2013). p(0) = p(1) = 1 are not of that form either,
so the content is n ≥ 2.

**Method.** Pentagonal recurrence for p(n); perfect-power test over prime
exponents only (a perfect power with composite exponent is also one with
a prime exponent), with exact modular screening (q-th power residues mod
the smallest prime r ≡ 1 mod q) and exact integer nth-root confirmation
for survivors. Sanity: first terms match OEIS.

**Result.** Holds for all **2 ≤ n ≤ 200,000** (p(200000) has 493 digits).
No perfect powers. Proof status: genuinely hard (perfect powers in
partition sequences); computation only.

## A000043 — Barina's Mersenne criterion (`oeis-a000043-2-c94bf689b721`)

**Restatement.** For prime p, let M = 2^p − 1 and let C(p) be the
congruence (p−1)^(2^p−2) ≡ 1 (mod M), i.e. (p−1)^(M−1) ≡ 1 (mod M).
Conjecture: C(p) holds **iff** M is prime or p is a Fermat number
p = 2^(2^m) + 1.

**Reformulation care.** The forward direction is elementary and provable:
if M is prime, C(p) is Fermat's little theorem (p−1 is coprime to M);
if p is a Fermat prime, the order of 2 mod M divides p and
p | 2^p − 2, so (p−1)^(M−1) = 2^(2^m·(M−1)) ≡ 1 (mod M). The conjectural
content is the converse: no composite M with non-Fermat p satisfies C(p)
— i.e. no Mersenne number is a base-(p−1) Fermat pseudoprime except
through the Fermat-prime case (p = 257, where M is composite but C(p)
holds; M_257 is divisible by 535006138814359).

**Method.** C(p) evaluated for every prime p ≤ 5000 by Mersenne-fold
modular exponentiation (cross-checked against built-in `pow`); each
C(p)-true case classified by Lucas–Lehmer primality of M and Fermat
status of p.

**Result.** Holds for all **primes p ≤ 5000** (669 primes). C(p) is true
exactly for p ∈ {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 257, 521,
607, 1279, 2203, 2281, 3217, 4253, 4423} — the Mersenne-prime exponents
in range plus the Fermat prime 257. No counterexample.

## A000051 — permanent equals 2^n + 1 (`oeis-a000051-2-1e9c27dc81ad`)

**Restatement.** For n ≥ 0, with N = n+1 and 0-based indices,
per(M) = 2^n + 1 where M(j,k) = −⌊(j−k−2)/N⌋. The matrix is
M(j,k) = 1 if k ≥ j−1, 0 if k ≤ j−2, except M(0,N−1) = 2.

**Result (proved).** Let B be the same matrix with corner entry 1
instead of 2. Then per(M) = per(B) + 1, since forcing σ(0) = N−1 leaves
a minor whose only admissible permutation is σ(j) = j−1 (j ≥ 1) by
descending forcing. And per(B) = 2^(N−1): writing j = σ⁻¹(N−1), the
rows i > j are forced to σ(i) = i−1 by descending induction, leaving a
B_j block, so per(B_N) = Σ_{j=0}^{N−1} per(B_j) = 2^(N−1) by induction.
Hence per(M) = 2^(N−1) + 1 = 2^n + 1. ∎

**Computation.** Exact subset-DP permanents confirm per = 2^n + 1 for
all **0 ≤ n ≤ 23** (N ≤ 24). This conjecture should be reclassified as
proved (elementary), pending formalization.

## A000002 — Kolakoski 10-blocks (`oeis-a000002-1-5a195900855a`)

**Restatement.** In the Kolakoski sequence (a(1) = 1), every aligned
block of 10 consecutive terms (positions 1–10, 11–20, …) contains 4, 5,
or 6 ones (Jon Perry, 2012).

**Method.** Two-pointer run-length generation (self-checked: the
run-length encoding of the generated prefix reproduces the sequence),
then exact per-block counts.

**Result.** Holds for the first **200,000,000 terms** (20,000,000
blocks): min ones per block 4, max 6; distribution 4: 4,071,470 /
5: 11,855,802 / 6: 4,072,728. No counterexample. Proof status: would
follow from strong discrepancy control of the Kolakoski word; not
proved here.

## Files

- `check_a000041_partitions.py` — partitions to 200,000 + exact perfect-power tests
- `check_a000043_mersenne.py` — C(p) for primes p ≤ 5000 + Lucas–Lehmer classification
- `check_a000051_permanent.py` — exact permanents for N ≤ 24
- `check_a000002_kolakoski.py` — Kolakoski generation to 2×10^8 terms + block counts

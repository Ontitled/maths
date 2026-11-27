#!/usr/bin/env python3
"""A000043: test Barina's conjecture.

For prime p, let M = 2^p - 1 and C(p) be the congruence
    (p-1)^(2^p - 2) == 1 (mod M),   i.e. (p-1)^(M-1) == 1 (mod M).
Conjecture: C(p) holds iff M is prime or p is a Fermat number
p = 2^(2^m) + 1.

The forward direction is elementary (Fermat's little theorem if M is
prime; order of 2 mod M divides p if p is a Fermat prime), so the
content is the converse: no composite M with non-Fermat p satisfies C(p).
We compute C(p) for all primes p <= LIMIT using Mersenne-fold modular
exponentiation, collect the p with C(p) true, and classify each by
Lucas-Lehmer primality of M and Fermat status of p. Any C(p)-true case
with M composite and p non-Fermat is a counterexample.
"""
import time

LIMIT = 5000


def primes_upto(m):
    sieve = bytearray(b"\x01") * (m + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(m ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i in range(2, m + 1) if sieve[i]]


def mersenne_pow(base, exp, p):
    """base^exp mod (2^p - 1) via Mersenne folding."""
    M = (1 << p) - 1

    def fold(x):
        while x >> p:
            x = (x & M) + (x >> p)
        if x >= M:
            x -= M
        return x

    result = 1
    b = base % M
    e = exp
    while e:
        if e & 1:
            result = fold(result * b)
        b = fold(b * b)
        e >>= 1
    return result


def lucas_lehmer(p):
    if p == 2:
        return True
    M = (1 << p) - 1
    s = 4
    for _ in range(p - 2):
        s = (s * s - 2) % M
    return s == 0


def is_fermat_prime(p):
    # p = 2^(2^m) + 1
    x = p - 1
    if x & (x - 1):
        return False
    e = x.bit_length() - 1
    return e >= 1 and e & (e - 1) == 0


def main():
    t0 = time.time()
    primes = primes_upto(LIMIT)
    c_true = []
    for p in primes:
        M = (1 << p) - 1
        if mersenne_pow(p - 1, M - 1, p) == 1:
            c_true.append(p)
    t1 = time.time()
    print(f"C(p) evaluated for {len(primes)} primes p <= {LIMIT} in {t1 - t0:.1f}s")
    print("p with C(p) true:", c_true)
    counterexamples = []
    for p in c_true:
        prime_m = lucas_lehmer(p)
        fermat = is_fermat_prime(p)
        print(f"p={p}: M prime={prime_m}, Fermat={fermat}")
        if not prime_m and not fermat:
            counterexamples.append(p)
    # cross-check fold against built-in pow on small primes
    for p in [11, 13, 17, 19, 23, 29, 31, 257]:
        M = (1 << p) - 1
        assert mersenne_pow(p - 1, M - 1, p) == pow(p - 1, M - 1, M), p
    print("fold cross-check vs built-in pow: OK")
    # p=257: M composite, exhibit a factor
    M257 = (1 << 257) - 1
    f = 535006138814359
    print("M_257 % 535006138814359 =", M257 % f)
    if counterexamples:
        print("COUNTEREXAMPLES:", counterexamples)
    else:
        print(f"RESULT: conjecture holds for all primes p <= {LIMIT} "
              f"(C(p) true exactly for Mersenne-prime exponents and Fermat prime 257)")


if __name__ == "__main__":
    main()

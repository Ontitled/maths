#!/usr/bin/env python3
"""A000041: test Zhi-Wei Sun's conjecture that no partition number p(n)
is a perfect power x^m (x > 1, m > 1).

Method: pentagonal recurrence for p(n); for each p(n) test prime exponents
q only (a perfect power with composite exponent is also one with a prime
exponent). Modular screening (q-th power residues mod the smallest prime
r = 1 mod q) eliminates most exponents; survivors get an exact integer
nth-root test, so the check is exact.
"""
import time
from sympy import integer_nthroot

N = 200_000


def partitions(n_max):
    p = [0] * (n_max + 1)
    p[0] = 1
    pent = []
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 > n_max and g2 > n_max:
            break
        sign = 1 if k % 2 == 1 else -1
        if g1 <= n_max:
            pent.append((g1, sign))
        if g2 <= n_max:
            pent.append((g2, sign))
        k += 1
    for n in range(1, n_max + 1):
        s = 0
        for g, sgn in pent:
            if g > n:
                break
            s += sgn * p[n - g]
        p[n] = s
    return p


def primes_upto(m):
    sieve = bytearray(b"\x01") * (m + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(m ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i in range(2, m + 1) if sieve[i]]


def is_prime_small(r):
    if r < 2:
        return False
    for d in range(2, int(r ** 0.5) + 1):
        if r % d == 0:
            return False
    return True


def build_screens(max_bits):
    screens = []
    for q in primes_upto(max_bits):
        k = 1
        while not is_prime_small(k * q + 1):
            k += 1
        r = k * q + 1
        residues = {pow(x, q, r) for x in range(r)}
        screens.append((q, r, residues))
    return screens


def perfect_power(y, screens):
    if y < 4:
        return None
    bits = y.bit_length()
    for q, r, residues in screens:
        if q > bits:
            break
        if (y % r) not in residues:
            continue
        root, exact = integer_nthroot(y, q)
        if exact:
            return (int(root), q)
    return None


def main():
    t0 = time.time()
    p = partitions(N)
    t1 = time.time()
    print(f"partitions to {N} computed in {t1 - t0:.1f}s; p({N}) has {len(str(p[N]))} digits")
    # sanity vs OEIS first terms
    assert p[:11] == [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42]
    screens = build_screens(p[N].bit_length())
    hits = []
    for n in range(2, N + 1):
        hit = perfect_power(p[n], screens)
        if hit:
            hits.append((n, hit))
            print("PERFECT POWER FOUND:", n, hit)
    t2 = time.time()
    print(f"perfect-power tests done in {t2 - t1:.1f}s")
    print("hits:", hits)
    print(f"RESULT: no p(n) is a perfect power for 2 <= n <= {N}" if not hits else "COUNTEREXAMPLE")


if __name__ == "__main__":
    main()

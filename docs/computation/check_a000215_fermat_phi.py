#!/usr/bin/env python3
"""A000215: Cloitre's conjecture "F is a Fermat prime iff phi(F-2) = (F-1)/2".

Mathematics (proved in REPORT.md): with F_n = 2^(2^n) + 1,
    F_n - 2 = prod_{i<n} F_i        (pairwise coprime)
    phi(F_n - 2) = prod_{i<n} phi(F_i) <= prod_{i<n} (F_i - 1) = 2^(2^n - 1) = (F_n - 1)/2,
with equality iff every F_i (i < n) is prime. Hence the criterion holds
iff F_0..F_{n-1} are all prime, i.e. iff n <= 5 (F_5 = 641 * 6700417).
Since F_5 is composite while the criterion holds at n = 5, the
conjecture's <= direction is false.

This script verifies the product identity, the phi values for n <= 6 by
direct factorization, and the F_5 factorization.
"""
from math import gcd

def F(n):
    return 2 ** (2 ** n) + 1

def factorize_small(m):
    f = {}
    d = 2
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f

def phi_from_factors(f):
    out = 1
    for p, e in f.items():
        out *= (p - 1) * p ** (e - 1)
    return out

# F_5 factorization check
assert F(5) == 641 * 6700417, "F5 factorization"
print(f"F_5 = {F(5)} = 641 * 6700417 (composite)")

# product identity and phi for n <= 6 (F_6 - 2 = prod F_i, i<6; factor each F_i)
known_factors = {
    0: {3: 1},
    1: {5: 1},
    2: {17: 1},
    3: {257: 1},
    4: {65537: 1},
    5: {641: 1, 6700417: 1},
}
# verify factorizations multiply back and factors are prime (trial division)
for i, f in known_factors.items():
    prod = 1
    for p, e in f.items():
        prod *= p ** e
        assert factorize_small(p) == {p: 1}, f"{p} not prime"
    assert prod == F(i), f"factorization of F_{i}"

for n in range(0, 7):
    prod = 1
    for i in range(n):
        prod *= F(i)
    assert prod == F(n) - 2
    phi_val = 1
    for i in range(n):
        phi_val *= phi_from_factors(known_factors[i])
    target = (F(n) - 1) // 2
    print(f"n={n}: F_n={F(n)}, phi(F_n-2)={phi_val}, (F_n-1)/2={target}, "
          f"criterion holds: {phi_val == target}")

print()
print("Criterion holds iff F_0..F_{n-1} all prime (product bound, equality case).")
print("F_0..F_4 prime, F_5 composite  =>  criterion holds exactly for n <= 5.")
print("At n=5 the criterion holds but F_5 is composite: <= direction DISPROVED.")

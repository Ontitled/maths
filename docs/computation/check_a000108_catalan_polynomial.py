#!/usr/bin/env python3
"""Test irreducibility over Q of sum_{k=0}^n C(k) x^k (OEIS A000108).

Method: exact finite-field certificates first.  If the polynomial factored
over Q, every rational factor degree would be a sum of a submultiset of the
factor degrees modulo p (for p not dividing the leading coefficient).
Intersecting the possible factor degrees over several primes often leaves no
possible degree, proving irreducibility.  Any n not settled this way falls
back to SymPy's exact factorisation over QQ.
"""

import argparse
import json
import sys
import time
from math import comb

from sympy import Poly, factor_list, primerange, symbols

x = symbols("x")


def catalan_coeffs(n: int) -> list[int]:
    return [comb(2 * k, k) // (k + 1) for k in range(n + 1)]


def mod_p_degrees(coeffs: list[int], p: int) -> list[int]:
    poly = Poly.from_list([c % p for c in reversed(coeffs)], x, modulus=p)
    _, factors = factor_list(poly)
    degrees: list[int] = []
    for factor, exponent in factors:
        degrees.extend([factor.degree()] * exponent)
    return degrees


def subset_sums(degrees: list[int], n: int) -> set[int]:
    bits = 1
    for d in degrees:
        bits |= bits << d
    return {d for d in range(1, n // 2 + 1) if (bits >> d) & 1}


def certificate(coeffs: list[int], primes: list[int]) -> dict | None:
    n = len(coeffs) - 1
    possible = set(range(1, n // 2 + 1))
    used: list[dict] = []
    for p in primes:
        if coeffs[-1] % p == 0:
            continue
        degrees = mod_p_degrees(coeffs, p)
        possible &= subset_sums(degrees, n)
        used.append({"prime": p, "degrees": degrees})
        if not possible:
            return {"method": "finite_field_degree_certificate", "primes": used}
    return None


def qq_factor_degrees(coeffs: list[int]) -> list[int]:
    poly = Poly.from_list(list(reversed(coeffs)), x, domain="QQ")
    _, factors = factor_list(poly)
    degrees: list[int] = []
    for factor, exponent in factors:
        degrees.extend([factor.degree()] * exponent)
    return sorted(degrees)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=200)
    parser.add_argument("--prime-limit", type=int, default=500)
    args = parser.parse_args()

    primes = list(primerange(2, args.prime_limit))
    start = time.time()
    fallbacks: list[int] = []
    counterexamples: list[dict] = []

    all_coeffs = catalan_coeffs(args.max_n)
    for n in range(1, args.max_n + 1):
        coeffs = all_coeffs[:n + 1]
        cert = certificate(coeffs, primes)
        if n % 25 == 0:
            print(f"n={n} elapsed={time.time() - start:.1f}s", file=sys.stderr, flush=True)
        if cert is None:
            fallbacks.append(n)
            degrees = qq_factor_degrees(coeffs)
            if degrees != [n]:
                counterexamples.append({"n": n, "factor_degrees_over_Q": degrees})
                break

    print(json.dumps({
        "conjecture": "sum_{k=0}^n C(k) x^k irreducible over Q for all positive n",
        "tested": f"1 <= n <= {args.max_n}",
        "holds": not counterexamples,
        "counterexamples": counterexamples,
        "qq_fallback_ns": fallbacks,
        "seconds": round(time.time() - start, 3),
    }, indent=2))


if __name__ == "__main__":
    main()

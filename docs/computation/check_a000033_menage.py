#!/usr/bin/env python3
"""Check A000033 conjecture p | a(n)+2a(n+p)+a(n+2p).

A000033 has a(n)=A058087(n,n-2), the t^2 coefficient in the menage hit
polynomial.  This script computes exact a(n) with the OEIS recurrence and
then tests the congruence for all primes p <= P_MAX and all n with n+2p <= N.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path


def load_terms(a_number: str) -> tuple[int, list[int]]:
    path = Path.home() / f"workspace/oeisdata-src/seq/A000/{a_number}.seq"
    offset = None
    terms: list[int] = []
    for line in path.read_text(errors="replace").splitlines():
        if line.startswith("%O"):
            offset = int(line.split()[2].split(",")[0])
        if line[:2] in {"%S", "%T", "%U"}:
            payload = line.split(" ", 2)[2]
            terms.extend(int(x) for x in re.findall(r"-?\d+", payload))
    if offset is None:
        raise ValueError(f"missing offset in {path}")
    return offset, terms


def primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    primes: list[int] = []
    for i in range(2, limit + 1):
        if sieve[i]:
            primes.append(i)
            if i * i <= limit:
                sieve[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return primes


def compute_a(n_max: int) -> list[int]:
    a = [0] * (n_max + 1)
    if n_max >= 1:
        a[1] = 0
    if n_max >= 2:
        a[2] = 2
    if n_max >= 3:
        a[3] = 3
    for n in range(4, n_max + 1):
        lhs = (n - 3) * (n - 2) * (2 * n - 5) * (2 * n - 7)
        rhs = (
            (n - 3) * (n - 2) * n * (2 * n - 7) ** 2 * a[n - 1]
            + (n - 4) * (n - 3) * n * (2 * n - 3) ** 2 * a[n - 2]
            + (n - 2) * n * (2 * n - 5) * (2 * n - 3) * a[n - 3]
        )
        q, r = divmod(rhs, lhs)
        if r != 0:
            raise ArithmeticError(f"recurrence division not exact at n={n}")
        a[n] = q
    return a


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n-max", type=int, default=10000)
    parser.add_argument("--p-max", type=int, default=1000)
    args = parser.parse_args()

    offset, terms = load_terms("A000033")
    assert offset == 1
    a = compute_a(args.n_max)
    oeis_check = all(a[offset + idx] == value for idx, value in enumerate(terms))

    primes = primes_upto(args.p_max)
    counterexamples = []
    tests = 0
    for p in primes:
        residues = [x % p for x in a]
        limit = args.n_max - 2 * p
        for n in range(1, limit + 1):
            tests += 1
            if (residues[n] + 2 * residues[n + p] + residues[n + 2 * p]) % p != 0:
                counterexamples.append({"n": n, "p": p})
                break
        if counterexamples:
            break

    result = {
        "conjecture_id": "oeis-a000033-1-f6f694a47899",
        "sequence": "A000033",
        "n_max_computed": args.n_max,
        "p_max": args.p_max,
        "primes_tested": len(primes),
        "congruence_tests": tests,
        "oeis_terms_match": oeis_check,
        "oeis_terms_checked": len(terms),
        "counterexamples": counterexamples,
        "holds": not counterexamples,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

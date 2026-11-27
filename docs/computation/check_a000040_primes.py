#!/usr/bin/env python3
"""Check A000040 conjecture loglog p_{n+1} - loglog p_n < 1/n.

Here p_n is the n-th prime with p_1=2, matching OEIS A000040's offset.
The script sieves primes up to LIMIT and checks every consecutive pair.
"""

from __future__ import annotations

import argparse
import json
import math


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=100_000_000)
    args = parser.parse_args()
    limit = args.limit

    # Odd-only sieve: index i represents 2*i+1.
    size = (limit + 1) // 2
    sieve = bytearray(b"\x01") * size
    sieve[0] = 0
    root = int(limit**0.5)
    for i in range(3, root + 1, 2):
        if sieve[i // 2]:
            start = (i * i) // 2
            sieve[start:size:i] = b"\x00" * (((size - 1 - start) // i) + 1)

    prev = 2
    prev_loglog = math.log(math.log(prev))
    n = 1  # prev is p_n
    checked = 0
    counterexample = None
    max_ratio = -1.0
    max_ratio_case = None
    min_margin = float("inf")
    min_margin_case = None
    max_gap = 0
    max_gap_case = None

    for idx in range(1, size):
        if not sieve[idx]:
            continue
        p = 2 * idx + 1
        if p > limit:
            break
        loglog_p = math.log(math.log(p))
        lhs = loglog_p - prev_loglog
        rhs = 1.0 / n
        checked += 1
        ratio = lhs / rhs
        margin = rhs - lhs
        gap = p - prev
        if ratio > max_ratio:
            max_ratio = ratio
            max_ratio_case = {"n": n, "p_n": prev, "p_next": p, "gap": gap, "lhs": lhs, "rhs": rhs, "ratio": ratio}
        if margin < min_margin:
            min_margin = margin
            min_margin_case = {"n": n, "p_n": prev, "p_next": p, "gap": gap, "lhs": lhs, "rhs": rhs, "margin": margin}
        if gap > max_gap:
            max_gap = gap
            max_gap_case = {"n": n, "p_n": prev, "p_next": p, "gap": gap}
        if not lhs < rhs:
            counterexample = {"n": n, "p_n": prev, "p_next": p, "lhs": lhs, "rhs": rhs}
            break
        prev = p
        prev_loglog = loglog_p
        n += 1

    result = {
        "conjecture_id": "oeis-a000040-6-1ddbeb178c65",
        "sequence": "A000040",
        "prime_limit": limit,
        "largest_prime_checked_as_p_next": prev,
        "consecutive_pairs_checked": checked,
        "counterexample": counterexample,
        "max_ratio_lhs_over_rhs": max_ratio_case,
        "min_margin_rhs_minus_lhs": min_margin_case,
        "max_prime_gap_seen": max_gap_case,
        "holds": counterexample is None,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

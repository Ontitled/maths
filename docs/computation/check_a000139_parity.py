#!/usr/bin/env python3
"""Test OEIS A000139 parity conjecture against A022341.

a(n) = 2(3n)! / ((2n+1)!(n+1)!).  Legendre's formula v2(m!) = m - s2(m)
gives the exact 2-adic valuation

    v2(a(n)) = s2(n) + s2(n+1) - s2(3n),

where s2 is the binary digit sum.  A022341 is the odd Fibbinary numbers:
odd n whose binary expansion has no adjacent 1 bits, i.e.
n % 2 == 1 and (n & (n >> 1)) == 0.
"""

import argparse
import json
import math
import re
import time
from pathlib import Path

SEQ_PATH = Path.home() / "workspace/oeisdata-src/seq/A022/A022341.seq"


def v2_a(n: int) -> int:
    return n.bit_count() + (n + 1).bit_count() - (3 * n).bit_count()


def is_odd_fibbinary(n: int) -> bool:
    return n % 2 == 1 and (n & (n >> 1)) == 0


def exact_a(n: int) -> int:
    return 2 * math.factorial(3 * n) // (math.factorial(2 * n + 1) * math.factorial(n + 1))


def oeis_terms() -> list[int]:
    terms: list[int] = []
    for line in SEQ_PATH.read_text().splitlines():
        if line.startswith(("%S ", "%T ", "%U ")):
            terms.extend(int(t) for t in re.findall(r"\d+", line.split(" ", 2)[2]))
    return terms


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=10_000_000)
    parser.add_argument("--exact-check-n", type=int, default=200)
    args = parser.parse_args()

    start = time.time()

    exact_mismatches = [
        n for n in range(args.exact_check_n + 1)
        if (exact_a(n) % 2 == 1) != (v2_a(n) == 0)
    ]

    terms = oeis_terms()
    oeis_max = max(terms)
    oeis_mismatches = [
        n for n in range(oeis_max + 1)
        if (v2_a(n) == 0) != (n in set(terms))
    ]

    first_mismatch = None
    odd_count = 0
    for n in range(args.max_n + 1):
        odd = v2_a(n) == 0
        if odd:
            odd_count += 1
        if odd != is_odd_fibbinary(n):
            first_mismatch = n
            break

    print(json.dumps({
        "conjecture": "a(n) odd iff n is a term of A022341 (odd Fibbinary numbers)",
        "v2_formula": "v2(a(n)) = s2(n) + s2(n+1) - s2(3n)",
        "binary_pattern": "n odd and (n & (n >> 1)) == 0",
        "exact_factorial_check": f"0 <= n <= {args.exact_check_n}",
        "exact_mismatches": exact_mismatches,
        "oeis_terms_checked": len(terms),
        "oeis_max_term": oeis_max,
        "oeis_mismatches": oeis_mismatches,
        "tested": f"0 <= n <= {args.max_n}",
        "holds": first_mismatch is None and not exact_mismatches and not oeis_mismatches,
        "first_mismatch": first_mismatch,
        "odd_count_in_range": odd_count,
        "seconds": round(time.time() - start, 3),
    }, indent=2))


if __name__ == "__main__":
    main()

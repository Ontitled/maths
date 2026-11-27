#!/usr/bin/env python3
"""Test OEIS A000110 conjecture: no Bell number is a perfect power.

Perfect power means x^m with x > 1 and m > 1 (so B_0 = B_1 = 1 do not count).
Bell numbers are generated exactly with the Bell triangle; each value is
tested with SymPy's exact perfect_power routine.
"""

import argparse
import json
import time

from sympy.ntheory.factor_ import perfect_power


def bell_numbers(max_n: int):
    row = [1]
    yield 0, 1
    for n in range(1, max_n + 1):
        new = [row[-1]]
        total = row[-1]
        for value in row:
            total += value
            new.append(total)
        row = new
        yield n, row[0]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=5000)
    args = parser.parse_args()

    start = time.time()
    hits = []
    max_bits = 0
    for n, value in bell_numbers(args.max_n):
        max_bits = max(max_bits, value.bit_length())
        result = perfect_power(value)
        if result:
            base, exponent = result
            hits.append({"n": n, "base": str(base), "exponent": int(exponent)})

    print(json.dumps({
        "conjecture": "No Bell number B_n equals x^m with x > 1, m > 1",
        "tested": f"0 <= n <= {args.max_n}",
        "holds": not hits,
        "perfect_powers_found": hits,
        "max_bit_length": max_bits,
        "seconds": round(time.time() - start, 3),
    }, indent=2))


if __name__ == "__main__":
    main()

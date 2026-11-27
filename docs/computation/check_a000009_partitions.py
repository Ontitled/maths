#!/usr/bin/env python3
"""Check A000009 conjecture about q(n) not dividing p(n), p(n)-1, p(n)+1.

q(n)=A000009(n) counts partitions of n into distinct parts; p(n)=A000041(n)
counts all partitions.  p(n) is computed by Euler's pentagonal recurrence.
q(n) is computed from prod_{m>=1}(1+x^m) =
    [sum_{k in Z} (-1)^k x^{k(3k-1)}] * [sum_{n>=0} p(n)x^n].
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


def pentagonal_numbers(limit: int) -> list[int]:
    out: list[int] = []
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 > limit and g2 > limit:
            break
        if g1 <= limit:
            out.append(g1)
        if g2 <= limit:
            out.append(g2)
        k += 1
    return out


def partition_numbers(limit: int) -> list[int]:
    pent = pentagonal_numbers(limit)
    p = [0] * (limit + 1)
    p[0] = 1
    for n in range(1, limit + 1):
        total = 0
        for idx, g in enumerate(pent):
            if g > n:
                break
            if (idx // 2) % 2 == 0:
                total += p[n - g]
            else:
                total -= p[n - g]
        p[n] = total
    return p


def distinct_partition_numbers(p: list[int], limit: int) -> list[int]:
    shifts: list[tuple[int, int]] = [(0, 1)]
    k = 1
    while True:
        e1 = k * (3 * k - 1)  # k >= 1 in sum_{k in Z} (-1)^k x^{k(3k-1)}
        e2 = k * (3 * k + 1)  # k -> -k
        if e1 > limit and e2 > limit:
            break
        sign = 1 if k % 2 == 0 else -1
        if e1 <= limit:
            shifts.append((e1, sign))
        if e2 <= limit:
            shifts.append((e2, sign))
        k += 1
    shifts.sort()
    q = [0] * (limit + 1)
    for n in range(limit + 1):
        total = 0
        for e, sign in shifts:
            if e > n:
                break
            total += sign * p[n - e]
        q[n] = total
    return q


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--n-max", type=int, default=200000)
    args = parser.parse_args()

    p = partition_numbers(args.n_max)
    q = distinct_partition_numbers(p, args.n_max)

    q_offset, q_terms = load_terms("A000009")
    p_offset, p_terms = load_terms("A000041")
    q_match = all(q[q_offset + i] == v for i, v in enumerate(q_terms))
    p_match = all(p[p_offset + i] == v for i, v in enumerate(p_terms))

    counterexamples = []
    for n in range(8, args.n_max + 1):
        qn = q[n]
        if p[n] % qn == 0 or (p[n] - 1) % qn == 0 or (p[n] + 1) % qn == 0:
            counterexamples.append({"n": n, "q_n": qn, "p_n_mod_q_n": p[n] % qn})
            break

    result = {
        "conjecture_id": "oeis-a000009-2-26d3bdf7b8aa",
        "sequence": "A000009",
        "n_max": args.n_max,
        "range_checked": f"8 <= n <= {args.n_max}",
        "oeis_q_terms_match": q_match,
        "oeis_p_terms_match": p_match,
        "counterexamples": counterexamples,
        "holds": not counterexamples,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

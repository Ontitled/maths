#!/usr/bin/env python3
"""Check A000001 conjecture a(i)*a(j) <= a(i*j) using local OEIS terms.

A000001 is the number of groups of order n.  The local oeisdata checkout has
%S/%T/%U terms for n=0..93; the b-file is only a Git LFS pointer in this
checkout, so this script uses the materialized sequence terms.
"""

from __future__ import annotations

import json
import math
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


def main() -> None:
    offset, terms = load_terms("A000001")
    assert offset == 0
    a = {n: terms[n] for n in range(len(terms))}
    n_max = max(a)

    counterexamples = []
    pairs_tested = 0
    coprime_pairs = 0
    noncoprime_pairs = 0
    min_slack = None
    min_slack_case = None
    max_ratio = -1.0
    max_ratio_case = None

    # Nonnegative i,j includes the trivial zero cases a(0)=0 in OEIS.
    for i in range(0, n_max + 1):
        for j in range(0, n_max + 1):
            if i * j > n_max:
                continue
            pairs_tested += 1
            lhs = a[i] * a[j]
            rhs = a[i * j]
            if lhs > rhs:
                counterexamples.append({"i": i, "j": j, "a_i": a[i], "a_j": a[j], "a_ij": rhs})
            if i >= 1 and j >= 1:
                if math.gcd(i, j) == 1:
                    coprime_pairs += 1
                else:
                    noncoprime_pairs += 1
                slack = rhs - lhs
                if min_slack is None or slack < min_slack:
                    min_slack = slack
                    min_slack_case = {"i": i, "j": j, "a_i": a[i], "a_j": a[j], "a_ij": rhs, "slack": slack}
                ratio = lhs / rhs if rhs else 0.0
                if ratio > max_ratio:
                    max_ratio = ratio
                    max_ratio_case = {"i": i, "j": j, "a_i": a[i], "a_j": a[j], "a_ij": rhs, "ratio": ratio}

    result = {
        "conjecture_id": "oeis-a000001-2-9e9dab7c7650",
        "sequence": "A000001",
        "n_max_from_oeis_terms": n_max,
        "pairs_tested_including_zero": pairs_tested,
        "positive_coprime_pairs": coprime_pairs,
        "positive_noncoprime_pairs": noncoprime_pairs,
        "counterexamples": counterexamples,
        "min_slack_positive": min_slack_case,
        "max_ratio_positive": max_ratio_case,
        "holds": not counterexamples,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

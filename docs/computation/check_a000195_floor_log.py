#!/usr/bin/env python3
"""A000195: test floor(log n) = floor(3 n^2 (n^(1/(3 n^2)) - 1)).

Write x = log n and delta(n) = 3 n^2 (exp(x/(3 n^2)) - 1) - x > 0, so the
RHS inside the floor is x + delta(n), with delta(n) ~ (log n)^2 / (6 n^2).
The floors can differ only if x lies within delta(n) below an integer m,
i.e. only for n = floor(e^m) (for n <= floor(e^m) - 1 the gap m - log n
exceeds ~1/e^m, dwarfing delta). So the decisive test is over the
candidates n_m = floor(e^m), done here with mpmath at precision high
enough to resolve e^m exactly. A direct float sweep over all n is also run.
"""
import math
import sys

from mpmath import mp, mpf, exp as mexp, log as mlog, floor as mfloor

DIRECT_N = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
M_MAX = int(sys.argv[2]) if len(sys.argv) > 2 else 2000

# --- direct sweep (float; margins tracked) ---
failures = []
min_ratio = None
min_ratio_n = None
for n in range(1, DIRECT_N + 1):
    x = math.log(n)
    delta = 3 * n * n * math.expm1(x / (3 * n * n)) - x
    if math.floor(x) != math.floor(x + delta):
        failures.append(n)
    gap = math.ceil(x) - x
    if gap > 0 and delta > 0:
        ratio = gap / delta
        if min_ratio is None or ratio < min_ratio:
            min_ratio, min_ratio_n = ratio, n
print(f"direct sweep n=1..{DIRECT_N}: failures={failures}")
print(f"  min (gap to next integer)/delta = {min_ratio:.6g} at n={min_ratio_n}")

# --- candidate test n_m = floor(e^m), high precision ---
worst = None  # (ratio, m)
cand_failures = []
for m in range(1, M_MAX + 1):
    mp.dps = int(m * 0.45) + 60
    em = mexp(mpf(m))
    n = int(mfloor(em))
    # verify floor at this precision
    assert mpf(n) < em < mpf(n + 1), f"floor unresolved at m={m}"
    x = mlog(mpf(n))
    gap = mpf(m) - x
    # delta via series to avoid catastrophic cancellation in exp(y)-1:
    # delta = 3n^2 (exp(y)-1-y), y = x/(3n^2), exp(y)-1-y = y^2/2 + y^3/6 + ...
    y = x / (3 * mpf(n) ** 2)
    delta = 3 * mpf(n) ** 2 * (y ** 2 / 2 + y ** 3 / 6 + y ** 4 / 24)
    if gap <= delta:
        cand_failures.append(m)
    ratio = gap / delta
    if worst is None or ratio < worst[0]:
        worst = (ratio, m)
    if m % 500 == 0:
        print(f"... m={m}", flush=True)

print(f"candidate test m=1..{M_MAX}: failures={cand_failures}")
print(f"  worst gap/delta ratio = {float(worst[0]):.6g} at m={worst[1]}")
print("  (ratio > 1 means floor(log n_m) = m-1 = floor(RHS); ratio <= 1 would be a counterexample)")

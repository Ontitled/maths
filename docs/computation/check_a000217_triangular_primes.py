#!/usr/bin/env python3
"""A000217: test that (T_n, T_{n+1}) always contains a prime, T_n = n(n+1)/2.

Segmented sieve (numpy) up to T_{N+1}; for each n record the first prime in
the interval and how tight the interval is (position of first prime).
"""
import sys

import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000
LIMIT = (N + 1) * (N + 2) // 2  # T_{N+1}

# small primes up to sqrt(LIMIT)
root = int(LIMIT ** 0.5) + 1
bs = bytearray(b"\x01") * (root + 1)
bs[0:2] = b"\x00\x00"
for i in range(2, int(root ** 0.5) + 1):
    if bs[i]:
        bs[i * i:root + 1:i] = b"\x00" * ((root - i * i) // i + 1)
primes = np.array([i for i in range(2, root + 1) if bs[i]], dtype=np.int64)

T = np.array([n * (n + 1) // 2 for n in range(N + 2)], dtype=np.int64)
found = np.zeros(N + 1, dtype=bool)
first_prime = np.zeros(N + 1, dtype=np.int64)

BLOCK = 1 << 25
lo = 0
while lo < LIMIT:
    hi = min(lo + BLOCK, LIMIT)
    arr = np.ones(hi - lo, dtype=bool)
    if lo == 0:
        arr[0:2] = False
    for p in primes:
        p = int(p)
        start = max(p * p, ((lo + p - 1) // p) * p)
        if start < hi:
            arr[start - lo::p] = False
    # intervals (T_n, T_{n+1}) intersecting [lo, hi)
    n_start = max(1, int(np.searchsorted(T, lo, side="right")) - 1)
    n_end = min(N, int(np.searchsorted(T, hi, side="left")))
    for n in range(n_start, n_end + 1):
        if found[n]:
            continue
        a = max(int(T[n]) + 1, lo)
        b = min(int(T[n + 1]), hi)
        if a >= b:
            continue
        seg = arr[a - lo:b - lo]
        if seg.any():
            found[n] = True
            first_prime[n] = a + int(np.argmax(seg))
    lo = hi
    print(f"... sieved to {hi} / {LIMIT}", flush=True)

missing = [int(n) for n in range(1, N + 1) if not found[n]]
print(f"N = {N}, LIMIT = T_{{N+1}} = {LIMIT}")
print(f"intervals with no prime: {missing}")

# tightness: first prime position within interval, as fraction of length n+1
offsets = first_prime[1:] - T[1:N + 1]
lengths = np.arange(2, N + 2, dtype=np.int64)  # T_{n+1}-T_n = n+1 -> index n gives n+1
frac = offsets / lengths
worst_n = int(np.argmax(frac)) + 1
print(f"latest first-prime: n={worst_n}, prime={int(first_prime[worst_n])}, "
      f"offset {int(offsets[worst_n - 1])} of interval length {worst_n + 1} "
      f"(fraction {frac[worst_n - 1]:.4f})")
max_off_n = int(np.argmax(offsets)) + 1
print(f"max absolute offset: n={max_off_n}, offset={int(offsets[max_off_n - 1])}, prime={int(first_prime[max_off_n])}")

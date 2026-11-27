#!/usr/bin/env python3
"""A000051: test Luschny's conjecture that 2^n + 1 is the permanent of
the (n+1) x (n+1) matrix M(j,k) = -floor((j - k - 2)/(n + 1)).

Indices are 0-based (j,k in 0..n); with N = n+1 the matrix is
    M(j,k) = 1 if k >= j-1, 0 if k <= j-2, except M(0,N-1) = 2.
Permanent computed exactly by subset DP (numpy-vectorized by popcount
layer), compared against 2^n + 1.
"""
import time
import numpy as np

N_MAX = 24  # matrix size N = n+1, so n up to 23


def matrix(N):
    M = np.zeros((N, N), dtype=np.int64)
    for j in range(N):
        for k in range(N):
            M[j, k] = -((j - k - 2) // N)  # Python // is floor division
    return M


def permanent(M):
    N = M.shape[0]
    size = 1 << N
    dp = np.zeros(size, dtype=np.int64)
    dp[0] = 1
    # popcount for all masks
    pop = np.zeros(size, dtype=np.int64)
    for mask in range(1, size):
        pop[mask] = pop[mask >> 1] + (mask & 1)
    for row in range(N):
        masks = np.nonzero(pop == row)[0]
        base = dp[masks]
        if not base.any():
            continue
        for col in range(N):
            bit = 1 << col
            sel = (masks & bit) == 0
            if not sel.any():
                continue
            targets = masks[sel] | bit
            np.add.at(dp, targets, base[sel] * M[row, col])
    return int(dp[size - 1])


def main():
    t0 = time.time()
    ok = True
    for N in range(1, N_MAX + 1):
        n = N - 1
        per = permanent(matrix(N))
        expected = 2 ** n + 1
        match = per == expected
        ok &= match
        print(f"n={n} N={N}: per={per} 2^n+1={expected} match={match}")
    print(f"elapsed {time.time() - t0:.1f}s")
    print(f"RESULT: permanent equals 2^n+1 for all 0 <= n <= {N_MAX - 1}" if ok else "COUNTEREXAMPLE")


if __name__ == "__main__":
    main()

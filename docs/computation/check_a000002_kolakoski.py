#!/usr/bin/env python3
"""A000002: test Jon Perry's conjecture that in the Kolakoski sequence,
every aligned block of 10 consecutive terms (positions 1-10, 11-20, ...)
contains 4, 5, or 6 ones.

Kolakoski sequence (a(1)=1): the run-length encoding of the sequence is
itself. Generated with the standard two-pointer run algorithm.
"""
import time
import numpy as np

LENGTH = 200_000_000  # multiple of 10


def kolakoski(length):
    seq = bytearray(length)
    seq[0] = 1
    seq[1] = 2
    seq[2] = 2
    read = 2          # index of next run length to consume (0-based)
    write = 3         # next position to fill
    current = 1       # value of next run (runs alternate 1,2,1,2,...)
    while write < length:
        run = seq[read]
        read += 1
        for _ in range(run):
            if write >= length:
                break
            seq[write] = current
            write += 1
        current = 3 - current
    return seq


def main():
    t0 = time.time()
    seq = kolakoski(LENGTH)
    t1 = time.time()
    print(f"generated {LENGTH} terms in {t1 - t0:.1f}s")
    print("first 30:", list(seq[:30]))
    # sanity: run-length encoding of seq must equal seq prefix
    runs = []
    val, cnt = seq[0], 1
    for x in seq[1:10000]:
        if x == val:
            cnt += 1
        else:
            runs.append(cnt)
            val, cnt = x, 1
    assert runs[:100] == list(seq[:100]), "run-length self-check failed"
    print("run-length self-check: OK")
    arr = np.frombuffer(bytes(seq), dtype=np.uint8).reshape(-1, 10)
    ones = (arr == 1).sum(axis=1)
    mn, mx = int(ones.min()), int(ones.max())
    bad = np.nonzero((ones < 4) | (ones > 6))[0]
    print(f"blocks checked: {len(ones)}; min ones per block: {mn}; max: {mx}")
    dist = {int(v): int((ones == v).sum()) for v in range(0, 11)}
    print("distribution of ones per block:", dist)
    if len(bad):
        b = int(bad[0])
        print(f"COUNTEREXAMPLE: block {b} (positions {10*b+1}-{10*b+10}) has {int(ones[b])} ones: {list(arr[b])}")
    else:
        print(f"RESULT: every aligned 10-block in the first {LENGTH} terms has 4, 5, or 6 ones")


if __name__ == "__main__":
    main()

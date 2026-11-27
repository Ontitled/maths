#!/usr/bin/env python3
"""A000172 Franel numbers: test a(n) == 2 (mod n^3) iff n prime, for n >= 2.

a(n) = sum_{k=0}^n C(n,k)^3, computed exactly via Franel's recurrence
    (n+1)^2 a(n+1) = (7n^2 + 7n + 2) a(n) + 8 n^2 a(n-1).
Prime direction is a theorem: for prime p, p | C(p,k) for 0<k<p, so every
interior cube is divisible by p^3 and a(p) = 2 mod p^3. The script verifies
that direction too, and searches composite n for counterexamples.
"""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 50000

# sieve for primality
is_prime = bytearray(b"\x01") * (N + 1)
is_prime[0:2] = b"\x00\x00"
for i in range(2, int(N ** 0.5) + 1):
    if is_prime[i]:
        step = i
        start = i * i
        is_prime[start:N + 1:step] = b"\x00" * ((N - start) // step + 1)

a_prev, a_cur = 1, 2  # a(0), a(1)
prime_failures = []
composite_counterexamples = []
composite_pass_mod_n = []
composite_pass_mod_n2 = []

for n in range(1, N + 1):
    if n == 1:
        a_n = a_cur
    else:
        # advance recurrence from index n-1 to n
        num = (7 * (n - 1) ** 2 + 7 * (n - 1) + 2) * a_cur + 8 * (n - 1) ** 2 * a_prev
        den = n * n
        assert num % den == 0
        a_prev, a_cur = a_cur, num // den
        a_n = a_cur
    if n < 2:
        continue
    cond = (a_n % (n ** 3)) == 2
    if is_prime[n]:
        if not cond:
            prime_failures.append(n)
    else:
        if cond:
            composite_counterexamples.append(n)
        if a_n % n == 2 % n:
            composite_pass_mod_n.append(n)
        if a_n % (n * n) == 2:
            composite_pass_mod_n2.append(n)
    if n % 10000 == 0:
        print(f"... n={n}", flush=True)

print(f"N = {N}")
print(f"prime failures (a(p) != 2 mod p^3): {prime_failures}")
print(f"composite counterexamples (a(n) == 2 mod n^3): {composite_counterexamples}")
print(f"composite n passing mod n only: count={len(composite_pass_mod_n)}, first 20={composite_pass_mod_n[:20]}")
print(f"composite n passing mod n^2: {composite_pass_mod_n2[:50]} (count {len(composite_pass_mod_n2)})")

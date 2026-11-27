# OEIS A000041 — partition numbers are never perfect powers

Corpus ID: `oeis-a000041-2-b8efafc1de9d`

OEIS statement (Zhi-Wei Sun, 2013): no partition number `a(n)` has the form
`x^m` with `m > 1` and `x > 1`.

## Precise restatement

> For all `n, x, m` with `x > 1` and `m > 1`, `p(n) ≠ x^m`, where `p(n)`
> is the number of partitions of `n`.

Edge cases are harmless: `p(0) = p(1) = 1`, while `x^m ≥ 2^2 = 4` under the
hypotheses, so the statement needs no lower bound on `n`. The hypotheses
`x > 1` and `m > 1` are both essential (`1 = 1^m = x^1`).

## Lean 4 statement draft (UNVERIFIED, statement only)

Mathlib already has the partition type `Nat.Partition n` (multisets of
positive integers summing to `n`, with a `Fintype` instance), so the
partition count is a one-line definition:

```lean
import Mathlib

namespace Maths.OEIS.A000041

/-- The partition function `p(n)`. -/
noncomputable def partitionCount (n : ℕ) : ℕ :=
  Nat.card (Nat.Partition n)

/-- Sun's conjecture (statement only). -/
theorem partition_never_perfect_power :
    ∀ n x m : ℕ, 1 < x → 1 < m → partitionCount n ≠ x ^ m := by
  sorry

end Maths.OEIS.A000041
```

## Assessment

- **Statable cleanly?** Yes — this is the cleanest statement of the batch.
  `Nat.Partition` is exactly OEIS's `a(n)` (order of parts irrelevant,
  `p(0) = 1`), and "perfect power" is elementary. No bridge lemma is
  needed beyond confirming `Nat.Partition`'s convention matches OEIS,
  which it does.
- **Proof realism:** Very low — this is a hard open problem, not an agent
  target. `p(n) = x^m` would force every prime exponent in `p(n)` to be
  divisible by `m`, simultaneously for all primes. The known tools are
  partition congruences (Ramanujan's mod 5/7/11 families, Ono's theorem
  that `p(n)` is divisible by any given prime infinitely often, and
  ℓ-adic/modular-form machinery), and they control `p(n)` modulo one prime
  power at a time — far from excluding a perfect power outright. Growth
  bounds (Hardy–Ramanujan) say nothing about exact power values. Even the
  special case "no `p(n)` is a perfect square" is open. Realistic agent
  work here is limited to computation (checking ranges) and formalizing
  background congruences, not a proof attempt.

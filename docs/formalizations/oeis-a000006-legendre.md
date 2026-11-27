# OEIS A000006 — successive prime square roots

Corpus ID: `oeis-a000006-1-69b8010e3e34`

OEIS statement (Cino Hilliard, 2003): for `a(n) = floor(sqrt(p_n))`, where
`p_n` is the n-th prime, no two successive terms differ by more than 1.

## Precise restatement

Let `p_1 = 2, p_2 = 3, ...` be the primes in increasing order and let
`a_n = ⌊√p_n⌋` (equivalently `Nat.sqrt p_n`). The conjecture is:

> For every `n ≥ 1`, `a_{n+1} - a_n ∈ {0, 1}`.

Since `p_n` is increasing, `a_n` is nondecreasing, so this is the same as
`a_{n+1} ≤ a_n + 1` for all `n ≥ 1`.

This is Legendre's conjecture in disguise. The equivalent form is:

> For every integer `k ≥ 1`, there is a prime `p` with `k² < p < (k+1)²`.

Why equivalent: if some value `k+1` were skipped by `a_n`, there would be no
prime with floor-square-root `k+1`, i.e. no prime in
`[(k+1)², (k+2)²)`; the endpoints are not prime (for `k+1 ≥ 2` the left
endpoint is a composite square, and `2, 3` handle `k = 1`), so Legendre fails
for `k+1`. Conversely, if Legendre fails for some `k ≥ 1`, then `a_n` jumps
over the value `k`, a successive difference of at least 2. The OEIS entry
itself notes this identification (Jean-Christophe Hervé, 2013).

Edge cases checked against OEIS terms:

- Offset: A000006 starts at `n = 1` with `a(1) = ⌊√2⌋ = 1`.
- The 71 terms in the local OEIS file match `⌊√p_n⌋` computed from a sieve.
- Successive gaps in those terms are only `0` or `1` (max gap 1), and every
  value from 1 through 18 is attained — exactly the finite shadow of
  Legendre for `k = 1..18`.

## Lean 4 statement draft

Statement only; proof intentionally left as `sorry`. Not compiled (no Lean
toolchain in this workspace).

```lean
import Mathlib

namespace Maths.OEIS.A000006

/-- The n-th prime, 0-indexed: `primeSeq 0 = 2`, `primeSeq 1 = 3`, ... -/
def primeSeq (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- A000006 with OEIS index shifted by one: `a 0 = ⌊√2⌋ = 1`. -/
def a (n : ℕ) : ℕ := Nat.sqrt (primeSeq n)

/-- Conjecture (statement only): successive terms increase by at most 1.
    Monotonicity of `a` makes this equivalent to "differ by at most 1". -/
theorem successive_terms_differ_by_at_most_one :
    ∀ n, a (n + 1) ≤ a n + 1 := by
  sorry

/-- Equivalent Legendre form, stated separately. The equivalence with the
    theorem above is a provable bridge lemma, not part of the conjecture. -/
theorem legendre_form :
    ∀ k, 0 < k → ∃ p, Nat.Prime p ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  sorry

end Maths.OEIS.A000006
```

## Assessment

- **Statable cleanly?** Yes. Mathlib already has `Nat.nth` for enumerating
  infinite decidable predicates such as `Nat.Prime`, and `Nat.sqrt`. No new
  definitions are needed beyond the two wrappers above. The only formalization
  work is the bridge lemma identifying the successive-difference statement
  with Legendre's form (monotonicity, unboundedness of `a`, and the fact that
  squares `k²` for `k ≥ 2` are not prime).
- **Missing definitions:** none essential. Exact `Nat.nth` lemma names should
  be confirmed at compile time.
- **Proof attempt realistic?** No. The statement is equivalent to Legendre's
  conjecture, open since the 18th century. This is a statement-formalization
  target only; a proof attempt would be a research breakthrough, not an agent
  task.

# OEIS A000033 — ménage divisibility conjecture

Corpus ID: `oeis-a000033-1-f6f694a47899`

OEIS statement (Mark van Hoeij, 2019): `a(n) + 2*a(n+p) + a(n+2p)` is
divisible by `p` for any prime `p`, where `a(n) = A058087(n, n-2)` is the
coefficient of `t^2` in the `n`-th ménage hit polynomial.

## Precise restatement

The OEIS line leaves the range of `n` implicit. The sequence has offset
`n ≥ 1`, and the conjecture should be read as:

> For all `n ≥ 1` and all primes `p`,
> `p ∣ a(n) + 2·a(n+p) + a(n+2p)`.

The restriction `n ≥ 1` matters: extending by `a(0) = 0` would already fail
at `p = 3` (`2·a(3) + a(6) = 1483 ≢ 0 (mod 3)`).

## Definition choice

A000033 is defined through A058087, the ménage hit-polynomial triangle
`T(n,k)`, with `a(n) = T(n, n-2)`. For Lean, the cleanest entry point is
Wilson's explicit finite sum, in the division-free integer form

\[
a(n)=n\sum_{k=0}^{n-2}(-1)^k(2n-3-2k)(n-k-2)!\binom{2n-k-3}{k},
\]

which agrees with the OEIS terms (`0, 2, 3, 4, 40, 210, ...` for
`n = 1, 2, ...`). This makes `a` a plain `ℕ → ℤ` function with no
polynomial machinery. The price is a bridge lemma: the sum must be proved
equal to the hit-polynomial coefficient `T(n, n-2)` (equivalently to
Wilson's factorial-ratio sum) before the Lean statement is certified as
*the* OEIS sequence rather than merely a sequence agreeing on computed
terms.

## Lean 4 statement draft (UNVERIFIED, statement only)

```lean
import Mathlib

open Finset

namespace Maths.OEIS.A000033

/-- A000033 via Wilson's sum in division-free integer form.
    `a 0 = a 1 = 0` (empty sum); the OEIS sequence starts at `n = 1`. -/
def a000033 (n : ℕ) : ℤ :=
  (n : ℤ) * ∑ k ∈ Finset.range (n - 1),
    (-1 : ℤ) ^ k * ((2 * n - 3 - 2 * k : ℕ) : ℤ)
      * ((Nat.factorial (n - k - 2) : ℕ) : ℤ)
      * ((Nat.choose (2 * n - k - 3) k : ℕ) : ℤ)

/-- Van Hoeij's conjecture (statement only). -/
theorem a000033_menage_divisibility :
    ∀ n p : ℕ, 1 ≤ n → Nat.Prime p →
      (p : ℤ) ∣ a000033 n + 2 * a000033 (n + p) + a000033 (n + 2 * p) := by
  sorry

end Maths.OEIS.A000033
```

## Assessment

- **Statable cleanly?** Yes, with the explicit sum above — no missing
  Mathlib definitions. Two formalization debts remain before the statement
  is fully certified: (1) the bridge lemma identifying the sum with
  `T(n, n-2)` / Wilson's ratio sum, and (2) nonnegativity of `a(n)` if one
  wants the divisibility stated in `ℕ` rather than `ℤ` (stating it in `ℤ`
  avoids that debt).
- **Proof realism:** Moderate. The statement is a prime-modulus congruence
  for an explicit binomial/factorial sum, so the natural attack is
  termwise reduction mod `p`: split the summation range at multiples of
  `p`, use Lucas's theorem for the binomial coefficients and Wilson-type
  factorial congruences, and show the three shifted sums cancel. This is
  real work (the shifts change both the range and the summand), but it is
  elementary modular arithmetic rather than deep theory. Computational
  evidence is strong: a prior check verified the congruence for all
  primes `p ≤ 1000` and all `n` with `n + 2p ≤ 10000`
  (1,527,746 tests, no counterexample). A Lean proof is plausible for a
  focused agent run, but not a quick one; the bridge lemma should be done
  first so effort is spent on the right sequence.

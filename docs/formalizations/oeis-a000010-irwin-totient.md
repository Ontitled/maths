# OEIS A000010 — Irwin's totient triple count

Corpus ID: `oeis-a000010-3-9e0591b4900b`

OEIS statement (Benedict W. J. Irwin, 2017): for `n > 1`, Euler's totient
`φ(n)` equals the number of triples `(a, b, c)` with `1 ≤ a, b, c ≤ n` and
`n·c - a·b = 1`.

Status note: the current OEIS entry already records this as true ("Irwin's
conjecture is true", Sela Fried, Dec 2025, with a linked proof). The corpus
record still labels it a conjecture candidate; it should be reclassified as a
theorem target, not an open problem.

## Precise restatement

For every integer `n > 1`:

> `φ(n) = #{ (a, b, c) ∈ [1, n]³ : n·c = a·b + 1 }`.

Writing the equation as `n·c = a·b + 1` avoids truncated natural subtraction;
over the integers it is identical to `n·c - a·b = 1`.

Edge cases:

- `n = 1` genuinely fails: the only triple is `(1, 1, 1)`, giving
  `1·1 - 1·1 = 0 ≠ 1`, so the count is `0`, while `φ(1) = 1`. The hypothesis
  `n > 1` is necessary.
- `a = n` or `b = n` can never occur for `n > 1`: then `a·b ≡ 0 (mod n)`,
  but the equation requires `a·b ≡ -1 (mod n)`.
- `c` is forced by `(a, b)`: if `n ∣ a·b + 1` then `c = (a·b + 1)/n`, and
  since `a, b ≤ n - 1` in any solution, `1 ≤ c ≤ n` automatically.

## Computational check

Python check (exact count; `c` is unique when it exists, so counting pairs
with `n ∣ a·b + 1` and `1 ≤ (a·b+1)/n ≤ n` counts triples exactly):

- Identity holds for every `n` from 2 through 500 (no failures).
- A brute-force triple loop agrees with the fast count for `n = 2..60`.
- Samples: `n = 10 → 4`, `n = 100 → 40`, `n = 200 → 80`, `n = 500 → 200`,
  matching `φ(n)` each time.
- `n = 1` gives count `0 ≠ φ(1) = 1`, confirming the `n > 1` hypothesis.

## Proof outline (counting argument)

1. For fixed `a, b`, there is at most one `c`, namely `c = (a·b + 1)/n`, and
   it exists in range iff `a·b ≡ -1 (mod n)` (the range check is automatic
   for `n > 1`, as noted above). So triples biject with pairs
   `(a, b) ∈ [1, n]²` satisfying `a·b ≡ -1 (mod n)`.
2. If `a·b ≡ -1 (mod n)` then `gcd(a, n) = 1`: `a` is a unit modulo `n`.
3. For each unit `a`, there is exactly one residue `b ≡ -a⁻¹ (mod n)`, and
   exactly one representative `b ∈ [1, n]` (in fact `b ∈ [1, n-1]`).
4. Units `a ∈ [1, n]` number exactly `φ(n)` (for `n > 1`, `a = n` is not a
   unit). Hence the triple count is `φ(n)`. ∎

## Lean 4 statement draft

Statement only; proof intentionally left as `sorry`. Not compiled (no Lean
toolchain in this workspace).

```lean
import Mathlib

open Finset

namespace Maths.OEIS.A000010

/-- Number of triples `(a, b, c) ∈ [1, n]³` with `n * c = a * b + 1`. -/
def tripleCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    fun t => n * t.2.2 = t.1 * t.2.1 + 1).card

/-- Irwin's identity (statement only). -/
theorem irwin_totient_triple_count :
    ∀ n, 1 < n → tripleCount n = Nat.totient n := by
  sorry

end Maths.OEIS.A000010
```

## Assessment

- **Statable cleanly?** Yes. `Nat.totient` and finite-set cardinality are
  already in Mathlib; the definition above is a direct transcription.
- **Missing definitions:** none. The natural proof route is a bijection with
  `(ZMod n)ˣ`, whose cardinality Mathlib already relates to `Nat.totient`
  (exact lemma name to confirm at compile time). The work is representative
  bookkeeping: passing between residues mod `n` and representatives in
  `[1, n]`, plus the automatic bound on `c`.
- **Proof attempt realistic?** Yes — this is an elementary counting argument,
  already proved in the literature (Fried 2025 per OEIS). A Lean proof is a
  realistic agent task: moderate length, no deep dependencies. Recommended
  first real proof target of the three.

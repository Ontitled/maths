# Statement fidelity review — batch 5

Scope: six `statement_review` records from FormalConjectures. Each Lean statement was compared with its docstring, the cited source statement, and the definitions it depends on. Boundary cases and quantifier scope were checked explicitly.

Value-question check: none of the six targets uses an `<theorem>.answer := sorry` definition. The two `question` records (spectral sets, Lucas–Fibonacci primes) are encoded as explicit propositions, so the value-question graduation block does not apply. Ordinary proof-body `sorry` is present in all six, as expected for a statement repository.

## Verdict table

| Record | Verdict | Graduate? | Difficulty | Agent proof realistic? | Key reason |
|---|---|---:|---:|---:|---|
| Barker conjecture | Faithful | Yes | 10/10 | No | `IsBarkerSequence` is exactly ±1 entries with \|C_k\| ≤ 1 for 0 < k < length; the zip/drop autocorrelation is the standard aperiodic autocorrelation. |
| CollatzLike (digit 2 in base 3 of 2^n) | Faithful | Yes | 10/10 | No | `2 ∈ Nat.digits 3 (2^n)` for n > 8 is exactly "not a sum of distinct powers of 3". |
| Multiplicative persistence | Faithful | Yes | 9/10 | No | `∃ k ≤ 11, (digitProduct^[k]) n < 10` is exactly persistence ≤ 11, with the correct zero convention. |
| Nowhere-dense spectral set | Faithful | Yes | 10/10 | No | Bounded + measurable + nowhere dense + positive measure + spectral in some dimension d ≥ 2 matches KLM Problem 7.1; `isSpectral` is the standard orthogonal-basis definition. |
| Lucas–Fibonacci sum primes | Faithful | Yes | 10/10 | No | `lucasFibonacciSum n = 2F_n + F_{n+2} = F_n + L_{n+1}`; infinitude of the prime-value set is the source question. |
| s-increasing r-tuples, strong bound | Faithful | Yes | 10/10 | No | `F n ≤ Real.sqrt n ^ 3` is Conjecture 1.8, F(n) ≤ n^{3/2}; `maximalLength` is a genuine finite maximum, not an `sSup` degeneracy. |

## Summary

All six statements pass the fidelity gate and should graduate from `statement_review` to open/claimable. None needs a statement fix. Full agent proofs are not realistic for any of the six; realistic agent work is limited to partial results, computations, and formalized background lemmas.

## Per-problem notes

### Barker conjecture (`barker_conjecture`)

- `aperiodicAutocorrelation a k = (List.zipWith (· * ·) a (a.drop k)).sum` is exactly C_k(a) = Σ_i a_i a_{i+k}.
- `IsBarkerSequence` requires every entry to be 1 or -1 and |C_k| ≤ 1 for all 0 < k < a.length. This is the standard Barker condition.
- Boundary cases: the empty list and singletons satisfy the predicate vacuously, but the conclusion `a.length ≤ 13` is unaffected.
- The file's test theorems confirm the length-13 example is Barker and a constant length-4 sequence is not, so the predicate is neither vacuous nor degenerate.

### CollatzLike (`CollatzLike`)

- A natural number is a sum of distinct powers of 3 iff its base-3 digits are all 0 or 1, i.e. iff digit 2 does not occur. `2 ∈ Nat.digits 3 (2^n)` is therefore the exact negation form of the source statement for n > 8.
- `Nat.digits` lists digits least-significant first; membership is order-insensitive, so no digit-order issue arises.
- The test theorem records that n = 8 is a genuine exception (2^8 = 256 has no base-3 digit 2), confirming the hypothesis `8 < n` is sharp and correctly placed.

### Multiplicative persistence (`multiplicative_persistence_conjecture`)

- `digitProduct` is the product of decimal digits, with an explicit `0 ↦ 0` convention (Mathlib's `Nat.digits 10 0 = []` would otherwise give product 1). Single digits are fixed points, matching the standard definition.
- `∃ k ≤ 11, (digitProduct^[k]) n < 10` holds iff the multiplicative persistence of n is at most 11: the least such k is the persistence, and any k reaching a single digit bounds it.
- The sharpness example 277777788888899 is verified in-file to reach 20 at step 10 and 0 at step 11, with no earlier single digit, so the bound 11 is correctly calibrated.

### Nowhere-dense spectral set (`exists_nowhereDense_spectralSet`)

- Source (KLM2023, Problem 7.1): can a bounded, nowhere dense subset of R^d of positive measure be spectral? The answer is negative for d = 1 and open for d ≥ 2. The Lean statement asks for existence in some dimension d ≥ 2, which is the affirmative side of that yes/no question (its negation is "no example in any dimension ≥ 2", the expected answer).
- Measurability is explicit in the Lean statement and is part of the source's definition of spectral set (bounded measurable set of positive measure).
- `isSpectral` (FormalConjecturesForMathlib) requires a spectral pair: positive finite measure and a family of exponential characters that is pairwise orthogonal with dense span in L^2(Ω). Positive measure plus boundedness gives finite measure; the exponentials are nonzero, so pairwise orthogonality plus completeness is the standard orthogonal-basis definition, and countability of the spectrum is automatic in the separable space L^2(Ω).
- `IsNowhereDense` is Mathlib's standard definition (closure has empty interior). No degenerate witness is possible: positive measure excludes null sets, and nowhere density excludes sets with interior.

### Lucas–Fibonacci sum primes (`infinitely_many_lucas_fibonacci_sum_primes`)

- `lucasFibonacciSum n = 2 * Nat.fib n + Nat.fib (n + 2)`. Since L_{n+1} = F_n + F_{n+2} (with F_0 = 0, F_1 = 1), this equals F_n + L_{n+1}, the form in the source introduction.
- The set `{p | p.Prime ∧ ∃ n, p = lucasFibonacciSum n}` being infinite is exactly "infinitely many primes of this form" (distinct prime values).
- Small cases are checked in-file: values 1, 4, 5, 9, 14 at n = 0..4 and primes 5, 23, 37, 97, 157 at n = 2, 5, 6, 8, 9, matching the source's initial prime list. Including n = 0, 1 adds only nonprimes and does not affect the statement.

### s-increasing r-tuples (`maximalLength_le_strong`)

- `lt₂ a b` says a_i < b_i for at least two coordinates i, matching the source's "2-less" relation. `IsIncreasing₂` is `List.Pairwise lt₂`, i.e. a^r <₂ a^s for all r < s, matching the source's 2-increasing sequences.
- `maximalLength n` is the supremum of lengths of 2-increasing lists of triples with coordinates in [n] = {1, ..., n}. The length set is nonempty (empty list) and bounded (a pairwise list cannot repeat a triple, since `lt₂` is irreflexive, so length ≤ n^3; the file also proves the n^2 bound), so the `sSup` is a genuine maximum rather than the unbounded-Nat degeneracy.
- `Real.sqrt n ^ 3` is n^{3/2}, and the coercion of `F n` to ℝ is the only reading. This is Conjecture 1.8 of Gowers–Long. The n = 0 case gives 0 ≤ 0.

## Files

- `barker.md`
- `collatzlike.md`
- `multiplicative-persistence.md`
- `spectral.md`
- `lucas-fibonacci.md`
- `s-increasing.md`

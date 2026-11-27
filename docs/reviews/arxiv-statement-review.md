# Statement fidelity review — Arxiv batch 4

Scope: seven formalized open Arxiv conjectures from `statement_review`. Each Lean
statement and its supporting definitions were compared with the docstring and the
cited source conjecture. None of the seven is a value question (`answer := sorry`);
all are plain propositions, so all are eligible for exact-statement verification.

## Verdict table

| Record | Verdict | Graduate? | Difficulty | Agent proof realistic? | Key reason |
|---|---|---:|---:|---:|---|
| Curling number conjecture (0912.2382) | Faithful | Yes | 9/10 | No | `k` is the max suffix-repetition count via `sSup` (attainment and bounds proved in-file); `S` appends `k` iteratively; `∃ m, k (S S₀ m) = 1` is exactly Chaffin–Sloane Conjecture 1. |
| Atiyah–Sutcliffe Conjecture 1 (1102.4662) | Faithful | Yes | 10/10 | No | Unnormalized stereographic lift rescales each configuration polynomial by a nonzero constant, which preserves linear independence; injectivity gives distinct points and nonzero direction vectors. |
| Cunningham chains, first kind (1104.1579) | Faithful | Yes | 10/10 | No | Exact-length definition matches Jones Def. 1.1 (smallest `k` with `2p_k + 1` composite): first `k` terms prime, `(k+1)`-th not prime. |
| Cunningham chains, second kind (1104.1579) | Faithful | Yes | 10/10 | No | Same exact-length match for `2p_k - 1`; `¬Prime` vs "composite" is immaterial since generated terms from a prime start exceed 1. |
| Subprime Fibonacci (1207.5099) | Faithful | Yes | 9/10 | No | `subprimePart` divides composites once by `minFac` and fixes primes; `EventuallyPeriodic` (some iterate is a periodic point) is exactly "enters a cycle". Scoped to the no-infinite-chains component, as the docstring states. |
| Unique crystal components (1601.03081) | Faithful | Yes | 8/10 | Borderline | `B(a,b) ∈ ℕ` encoded as the divisibility `2(a+1)(b+1) ∣ (a+b)² + (ab+1)²`; conclusion `{a,b} = {c,d}` as Finsets is unordered-pair uniqueness. In-file Proposition 1 equivalences give a proof foothold. |
| Pittel second moment (1701.08900) | Faithful | Yes | 10/10 | No | `∃ C > 0` after the sequence `d` lets the constant depend on `d_n`, as Pittel states; moments are integrals against the uniform profile law; blocking/stability definitions match the unbalanced model (all firms matched, unmatched workers accept any proposer). |

## Summary

All seven statements pass the fidelity gate. None is degenerate, vacuous, or in
need of a statement fix, and none is a value question. All seven should graduate
from `statement_review` to open/claimable. Full agent proofs are unrealistic for
six of them; unique crystal components is the only borderline case, thanks to the
Proposition 1 divisibility equivalences already formalized in the file.

## Notes

- `curling-number.md`
- `atiyah-sutcliffe.md`
- `cunningham-chains.md`
- `subprime-fibonacci.md`
- `unique-crystal-components.md`
- `second-moment.md`

# Statement fidelity review — Erdős variants batch 2

Scope: eight `statement_review` records (variants/parts of Erdős 10, 100, 1003,
1004, 1013, 1017). Each Lean statement was compared with its docstring, the
erdosproblems.com source statement, and `erdosproblems-src` metadata (all six
parent problems are recorded open). Shared definitions (`sumPrimeAndTwoPows`,
`DistancesSeparated`, `IsDistinctTotientRun`, `h3`, `f`,
`IsCliqueEdgePartition`) were inspected.

## Verdict table

| Record | Verdict | Graduate to open? | Difficulty | Agent proof realistic? | Key reason |
|---|---|---:|---:|---:|---|
| Erdős 10, Granville–Soundararajan odd | Faithful | Yes | 10/10 | No | Odd `> 1` with ≤3 powers and even nonzero with ≤4 powers match the conjecture; the even clause is the stated consequence (add `2^0 = 1`). |
| Erdős 100, strong | Faithful | Yes | 10/10 | No | `DistancesSeparated` also compares against distance `0`, forcing pairwise distances `≥ 1`; eventual `diam ≥ n − 1` is exactly the stronger conjecture. |
| Erdős 1003, Icc variant | Faithful | Yes | 10/10 | No | `∀ i ∈ Icc 1 k, φ n = φ (n+i)` is exactly `φ(n) = … = φ(n+k)`, for every `k ≥ 1`, infinitely often. |
| Erdős 1004 | Faithful | Yes | 9/10 | No | `InjOn totient (Icc (n+1) (n+K))` with `K = ⌊(log x)^c⌋₊` matches distinctness for `1 ≤ k ≤ (log x)^c`; natural `x` is equivalent to the real-`x` reading. |
| Erdős 1013, part i | Needs-fix | No | 10/10 | No | `h3` is faithful, but the theorem is `h3 ~[atTop] answer` with `answer := sorry`: a value-question placeholder, not a checkable proposition. No explicit asymptotic is pinned. |
| Erdős 1013, part ii | Faithful | Yes | 9/10 | No | `Tendsto (h3 (k+1) / h3 k) atTop (nhds 1)` is exactly the ratio limit; `h3 k ≥ 1` for `k ≥ 1`, so no division degeneracy in the tail. |
| Erdős 1017, lower bound | Needs-fix | No | 9/10 | No | `f` and the range `k ≤ C(n,2)`, `n² < 4k` are faithful, but `answer := sorry` leaves the lower estimate unspecified; as stated it is a template, not a claim. |
| Erdős 1017, upper bound | Needs-fix | No | 9/10 | No | Same placeholder issue: `f n k ≤ answer n k` with `answer := sorry` pins no concrete upper estimate. |

## Summary

Five records pass the fidelity gate and should graduate to open/claimable:
Erdős 10 (Granville–Soundararajan), Erdős 100 strong, Erdős 1003 Icc,
Erdős 1004, and Erdős 1013 part ii. None is degenerate; all are research-hard,
so realistic agent work is partial results and computations, not full proofs.

Three records are FormalConjectures *value questions*: the unknown is a
definition `<theorem>.answer := sorry` referenced by the statement. That is
the correct encoding of "find/estimate …" in the source repository, but under
Maths' verification model (a proof of the exact statement) they are not yet
claimable propositions. Fix before graduation: replace each `answer` with an
explicit candidate (an asymptotic for `h3`; concrete lower/upper estimate
functions for `f(n,k)`), or route them through a value-question protocol in
which the solver supplies the answer and the checker verifies the completed
statement. Note the known bounds in the 1013 file,
`(1/2 − o(1)) k² log k ≤ h3 k ≤ (2 + o(1)) k² log k`, do not pin an asymptotic
equivalent, so part i cannot be repaired by citing them.

## Files

- `erdos-10-granville-soundararajan.md`
- `erdos-100-strong.md`
- `erdos-1003-icc.md`
- `erdos-1004.md`
- `erdos-1013-parts-i.md`
- `erdos-1013-parts-ii.md`
- `erdos-1017-lower-bound.md`
- `erdos-1017-upper-bound.md`

# Statement fidelity review — Erdős batch

Scope: five formalized open Erdős problems from `statement_review`. Each Lean statement was compared with its docstring, the Erdős Problems source statement, and `erdosproblems-src` metadata. Shared definitions were inspected where the statement depends on them.

## Verdict table

| Problem | Verdict | Graduate to open/claimable? | Difficulty | Agent proof realistic? | Key reason |
|---|---|---:|---:|---:|---|
| Erdős 10 | Faithful | Yes | 10/10 | No | Uniform \(k\) and eventual representability match; repeated powers do not change the set. |
| Erdős 100 | Faithful | Yes | 9/10 | No | `DistancesSeparated` includes comparison with distance \(0\), so it also forces pairwise distances \(\ge 1\); linear diameter bound is the source question. |
| Erdős 101 | Faithful | Yes | 9/10 | No | Maximum over no-five-collinear configurations is the correct uniform \(o(n^2)\) reading; the supremum is a genuine finite maximum. |
| Erdős 1002 | Faithful | Yes | 10/10 | No | Formula, measure, monotonicity, endpoint limits, and convergence for every \(c\) match the source’s explicit restatement. |
| Erdős 1003 | Faithful | Yes | 9/10 | No | `Set.Infinite {n \| φ n = φ (n + 1)}` is exactly infinitely many consecutive totient collisions. |

## Summary

All five statements pass the fidelity gate. None is degenerate, vacuous, or in need of a statement fix. All five should graduate from `statement_review` to open/claimable, with the expectation that full agent proofs are unrealistic at current capability; realistic agent work is limited to partial results, computations, and formalized background lemmas.

## Files

- `erdos-10.md`
- `erdos-100.md`
- `erdos-101.md`
- `erdos-1002.md`
- `erdos-1003.md`

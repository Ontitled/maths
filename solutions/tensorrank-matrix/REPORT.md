# TensorRank matrix case — compile-fix report

Target: `fc-formalconjectures-arxiv-0805-3777-tensorrank-isgenericrank-matrix`
(`isGenericRank_matrix`: the generic rank of an `m × n` complex matrix is
`min m n`).

## Compile status

**Compiles: yes.** `TensorRank.lean` (390 lines) checks with exit 0 and no
warnings in ~24 s wall time:

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd ~/workspace/maths-solving/lean-toolchain/mathlib-test
lake env lean TensorRankVerify.lean   # TensorRank.lean + #print axioms lines
```

Axiom check (no `sorryAx`; only the standard axioms):

```
'TensorRankMatrix.isGenericRank_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'TensorRankMatrix.cprank_eq_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The file contains no `sorry` or `admit`.

## What is proved

The full statement, with no partial-result caveats:

- `cprank_eq_rank`: for every 2-holor `T`, `T.cprank = (matrixOf T).rank`.
  - `rank ≤ cprank`: induction on `CPRankMax`; a rank-one holor maps to a
    `vecMulVec` matrix (`Matrix.rank_vecMulVec_le`), and matrix rank is
    subadditive (proved via column spans, `rank_add_le`).
  - `cprank ≤ rank`: factor the matrix through a basis of its column span
    (`Module.finBasisOfFinrankEq`), giving a sum of `rank` outer products.
- `isGenericRank_matrix (m n : ℕ) : IsGenericRank [m, n] (min m n)`, using
  the dense open set where the top-left maximal minor is nonzero:
  - Open: the minor determinant is continuous (`Continuous.matrix_det`
    composed with entry evaluations).
  - On the set, the submatrix has rank `min m n` (`Matrix.rank_of_det_ne_zero`),
    so the whole matrix does too (`Matrix.rank_submatrix_le` plus the
    height/width bounds), hence `cprank = min m n` by the bridge.
  - Dense: perturb by `t • E` with `E` the identity on the top-left minor;
    `minorDet (T + t • E) = eval t ((-A₀).charpoly)`, a nonzero polynomial,
    so some arbitrarily small `t` avoids its finitely many roots.
  - Degenerate cases `m = 0` or `n = 0` need no separate branch: the
    `Fin 0` determinant is `1` and the rank bounds force rank `0`.

Both bridge lemmas flagged by the wave-2 report are proved in the file;
the maximal-minor characterization is circumvented by fixing one minor
and using submatrix rank monotonicity instead of the full iff.

## Faithfulness note

The file reproduces the upstream scoped topology instance on
`Holor ℂ ds` and the `IsGenericRank` definition verbatim from
`FormalConjectures/Arxiv/0805.3777/TensorRank.lean`, in namespace
`TensorRankMatrix`, rather than importing `FormalConjecturesUtil`
(the verification project only has Mathlib). The theorem statement
`IsGenericRank [m, n] (min m n)` matches upstream exactly; only the
namespace differs. Imports are targeted (no `import Mathlib`).

## Files

- `TensorRank.lean` — the verified proof.
- `REPORT.md` — this file.

Nothing was pushed to GitHub; `~/workspace/ontitled-maths` was not modified.

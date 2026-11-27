# TensorRank batch 2 — known-result proofs report

Track: KNOWN-RESULT PROOFS batch 2 (TensorRank), Ontitled/maths.
Source: `FormalConjectures/Arxiv/0805.3777/TensorRank.lean`.
No Lean toolchain is installed on this VM, so **nothing here is claimed
solved**; all Lean attempts are UNVERIFIED. Nothing was pushed to GitHub and
`~/workspace/ontitled-maths` was not modified.

## Per-problem status

| Problem | Status | Summary |
|---|---|---|
| `isGenericRank_matrix` | proof_complete_unverified | Complete math proof (dense open set of full-rank matrices via maximal minors; perturbation `A + tE`). Lean blocked on two bridge lemmas: `Holor.cprank` = `Matrix.rank` for 2-tensors, and the maximal-minor characterisation of full rank. |
| `isMaxRank_two` | proof_sketch | Atkinson–Stephens bound `m + min m ⌊n/2⌋` via Kronecker canonical form of the slice pencil; sharpness by explicit pencil/W-tensor-type examples. Lean blocked: no pencil/Kronecker API, no GL-invariance or slice API for `Holor`. |
| `cprank_le_of_three_slices` | proof_sketch | SMS10 bound `2n − 1` by normalising one slice to `diag(I_s, 0)`, splitting off `s` terms, bounding the residual by the two-slice estimate. Lean blocked on slice API, mode-wise GL-invariance, matrix rank normal form, and dependence on `isMaxRank_two` machinery. |

## Computational checks (verify.py — all passed)

- Generic matrices of sizes 1×5, 3×3, 4×7, 6×2 have rank `min m n`;
  rank-1 5×5 perturbed by `10⁻⁶`/`10⁻³` noise becomes rank 5.
- Formula `m + min m ⌊n/2⌋` matches known maximal ranks for
  2×2×2, 2×2×3, 2×3×3, 2×3×4, 2×3×5, 2×4×4. W-tensor ALS: rank-2 residual
  `0.0045` (positive; small due to border rank 2), rank-3 residual `3.8e-12`.
- Random `n × n × 3` tensors (`n = 2, 3, 4`) fit ALS decompositions with
  `2n − 1` terms at residual `~1e-12`.

## Files

- `isgenericrank-matrix.md`
- `ismaxrank-two.md`
- `cprank-le-of-three-slices.md`
- `verify.py`
- `REPORT.md` (this file)

## Recommended formalisation order

1. `isGenericRank_matrix` first — needs only the `Holor`↔`Matrix` rank
   bridge and minor API; self-contained.
2. `isMaxRank_two` second — the pencil machinery it needs is the bottleneck
   for the whole file.
3. `cprank_le_of_three_slices` last — depends on the two-slice estimate.

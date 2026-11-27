# TensorRank two-slice machinery — report

Status: **partial progress** toward `isMaxRank_two`, with the `[2,2,2]` case
proved completely. `cprank_le_of_three_slices` is **not** proved.

Deliverable: `TensorRankTwo.lean` in this directory (namespace
`TensorRankTwo`, self-contained; includes the matrix-case bridge
`cprank_eq_rank` from the prior `tensorrank-matrix` work).

## What is proved

All theorem names below are in namespace `TensorRankTwo`.

### Slice decomposition of two-slice holors

- `sliceMatrix T k` extracts the two `m × n` slice matrices of
  `T : Holor ℂ [2, m, n]`, and `ofSlices A B` rebuilds a holor from a slice
  pair.
- `slice_ofSlices_zero`, `slice_ofSlices_one`: the slices of `ofSlices A B`
  are `A` and `B`.
- `ofSlices_sliceMatrix`: `ofSlices (sliceMatrix T 0) (sliceMatrix T 1) = T`.
- `cprank_le_rank_add_rank`:
  `T.cprank ≤ (sliceMatrix T 0).rank + (sliceMatrix T 1).rank`.

### Rank-one decomposition characterization

`HasDecomp r A B` means `(A, B)` is a sum of at most `r` terms
`(α • R, β • R)` with `R.rank ≤ 1`.

- `hasDecomp_of_cprankMax`: `CPRankMax r T → HasDecomp r (sliceMatrix T 0) (sliceMatrix T 1)`.
- `cprankMax_ofSlices_of_hasDecomp`: `HasDecomp r A B → CPRankMax r (ofSlices A B)`.
- `cprankMax_iff_hasDecomp`: the two directions combined as an iff.

### GL-invariance of cprank under mode-wise invertible maps

Mode actions are defined on slices: `mode1 G` mixes the two slices by a
`2 × 2` matrix, `mode2 P` left-multiplies both slices by `P`, `mode3 Q`
right-multiplies both slices by `Q`.

- One-direction bounds for arbitrary matrices: `cprank_mode1_le`,
  `cprank_mode2_le`, `cprank_mode3_le` (transformed cprank ≤ original cprank).
- Equalities under an explicit one-sided inverse:
  - `cprank_mode1_eq`: `G' * G = 1 → (mode1 G T).cprank = T.cprank`
  - `cprank_mode2_eq`: `P' * P = 1 → (mode2 P T).cprank = T.cprank`
  - `cprank_mode3_eq`: `Q * Q' = 1 → (mode3 Q T).cprank = T.cprank`

### Bounds

- `cprank_le_two_mul_min`: for `T : Holor ℂ [2, m, n]`,
  `T.cprank ≤ 2 * min m n`. This matches the `isMaxRank_two` upper bound
  only when `n ≥ 2m`; the sharp bound `m + min m (n / 2)` in the
  intermediate range is not proved.
- `rank_le_one_of_det_eq_zero_fin_two`: a singular `2 × 2` complex matrix
  has rank `≤ 1` (explicit outer-product decomposition).
- `exists_det_sub_smul_eq_zero_fin_two`: if `B.det ≠ 0`, some `lam` makes
  `(A - lam • B).det = 0` (`det (A - lam B)` is quadratic in `lam` with
  leading coefficient `det B`).
- `cprank_le_three_two_two_two`: every `T : Holor ℂ [2, 2, 2]` has
  `T.cprank ≤ 3`, by the pencil argument plus mode-1 invariance.

### Complete `[2,2,2]` case

- `Wtensor`: the W tensor via slices `!![0,1;1,0]`, `!![1,0;0,0]`.
- `cprank_Wtensor`: `Wtensor.cprank = 3` (lower bound: a two-term
  decomposition would force some `A - lam B` to have rank `≤ 1`, but
  `det (A - lam B) = -1` for all `lam`).
- `isMaxRank_two_two_two`: `IsMaxRank [2, 2, 2] 3`, the `m = n = 2`
  instance of the `isMaxRank_two` formula `2 + min 2 (2 / 2) = 3`.
  (`IsMaxRank` is the definition copied from the upstream statement file.)

## What is not proved

- General `isMaxRank_two` for arbitrary `2 ≤ m ≤ n`: the sharp upper bound
  `m + min m (n / 2)` (needs the Kronecker/pencil canonical-form argument
  beyond the `2 × 2` case) and matching lower-bound examples for general
  `m, n` remain open in this work.
- `cprank_le_of_three_slices` (`T.cprank ≤ 2 * n - 1` for
  `T : Holor ℂ [n, n, 3]`): no `[n, n, 3]` theorem is proved here; the
  two-slice machinery above is the intended foundation but the three-slice
  argument itself is not formalized.

## Verification

Compiled clean (exit 0, no errors, no `sorry`) with Lean 4.33.1:

```
export PATH="$HOME/.elan/bin:$PATH"
cd ~/workspace/maths-solving/lean-toolchain/mathlib-test
lake env lean ~/workspace/maths-solving/tensorrank-two/TensorRankTwo.lean
```

The file ends with `#print axioms` for `cprank_eq_rank`,
`cprankMax_iff_hasDecomp`, `ofSlices_sliceMatrix`,
`cprank_le_rank_add_rank`, `hasDecomp_of_cprankMax`,
`cprankMax_ofSlices_of_hasDecomp`, `cprank_mode1_eq`, `cprank_mode2_eq`,
`cprank_mode3_eq`, `cprank_le_two_mul_min`,
`rank_le_one_of_det_eq_zero_fin_two`,
`exists_det_sub_smul_eq_zero_fin_two`, `cprank_le_three_two_two_two`,
`cprank_Wtensor`, and `isMaxRank_two_two_two`. Every one reports exactly
`[propext, Classical.choice, Quot.sound]` — no `sorryAx`.

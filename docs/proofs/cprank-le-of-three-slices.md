# cprank_le_of_three_slices — rank of an n×n×3 tensor is at most 2n−1

Record: `fc-formalconjectures-arxiv-0805-3777-tensorrank-cprank-le-of-three-slices`
Status: **proof_sketch** (known result [SMS10, Theorem 4.5]; proof mechanism identified, full reconstruction and Lean formalisation blocked on missing slice/pencil API — UNVERIFIED)

## Exact Lean statement

```lean
theorem cprank_le_of_three_slices {n : ℕ} (hn : 1 ≤ n) (T : Holor ℂ [n, n, 3]) :
    T.cprank ≤ 2 * n - 1
```

Note `2 * n - 1` is natural subtraction; with `hn : 1 ≤ n` it equals the
integer `2n − 1 ≥ 1`. For `n = 1` the bound says every `1 × 1 × 3` tensor
has rank at most 1, which is true (the space is 3-dimensional of vectors,
each decomposable).

## Mathematical proof (sketch)

Write `T` via its three `n × n` slices `A, B, C` along the third mode. The
trivial bound `rank A + rank B + rank C ≤ 3n` must be improved by `n + 1`.

The Sumi–Miyazaki–Sakata proof proceeds by reduction to the pencil case:

1. **Flattening reduction.** Let `r` be the rank of the mode-3 flattening,
   i.e. the dimension of `span{A, B, C}` as matrices after flattening the
   first two modes jointly — more precisely one first replaces `(A, B, C)`
   by a basis of their span under invertible transformations in the third
   mode (which do not change CP rank). If the slices span only a
   2-dimensional space, `T` is essentially a `2 × n × n` tensor and the
   Atkinson–Stephens bound for two slices gives rank `≤ n + ⌊n/2⌋ ≤ 2n − 1`
   for `n ≥ 1` (with equality concerns only at small `n`, checked directly).

2. **Three independent slices.** Otherwise, apply invertible transformations
   in modes 1 and 2 to put `A` in rank normal form `diag(I_s, 0)` with
   `s = rank A`. Decompose `T` as the sum of the `s` rank-one terms coming
   from the `I_s` block (each `e_i ⊗ e_i ⊗ w_i` after absorbing the third-mode
   coordinates) plus a residual tensor supported on the complementary
   `(n − s)`-dimensional row/column space in modes 1–2 but with all three
   slices. The residual is an `(n − s) × (n − s) × 3` problem in which the
   first slice vanishes, i.e. a two-slice problem, bounded by the pencil
   estimate. Optimising over `s` (worst case `s = n − 1` or the boundary
   cases) yields total `≤ 2n − 1`. The `−1` (rather than `2n`) comes from the
   fact that when `s = n` (some slice invertible) one normalises `A = I` and
   a simultaneous-triangularisation/counting step saves one term; when
   `s ≤ n − 1` the residual bound already gives `≤ 2n − 2 + 1`.

The full proof in [SMS10] makes step 2 precise via their maximal-rank
estimates for pencils; the reconstruction here identifies the mechanism but
does not reproduce every case distinction, hence proof_sketch.

## Lean attempt (UNVERIFIED — not compiled)

Needed API, none present in `TensorRank.lean` or Mathlib's `Holor` surface
as far as visible here:

- slice decomposition of `Holor ℂ [n, n, 3]` into three matrices, with
  cprank subadditivity over slices;
- invariance of cprank under invertible mode-wise transformations;
- the two-slice (pencil) bound `cprank ≤ n + ⌊n/2⌋` for `2 × n × n`, i.e.
  essentially `isMaxRank_two` specialised — so this target depends on the
  previous one;
- rank normal form for matrices (`Matrix.rank` API has the pieces:
  existence of invertible `P, Q` with `P * A * Q` diagonal — itself a
  nontrivial assembly).

Skeleton:

```lean
theorem cprank_le_of_three_slices {n : ℕ} (hn : 1 ≤ n) (T : Holor ℂ [n, n, 3]) :
    T.cprank ≤ 2 * n - 1 := by
  -- slice T into A B C; normalise A; split off I_s block; bound residual
  -- by the two-slice estimate; optimise over s = rank A
  sorry
```

Blockers: the four API items above, in particular dependence on the
`isMaxRank_two` machinery.

## Computational check

`verify.py` §3: random complex `n × n × 3` tensors for `n = 2, 3, 4` admit
ALS CP decompositions with `2n − 1` terms at residual `~1e-12`, consistent
with the bound (generic rank is below `2n − 1`, so this is a sanity check,
not evidence of sharpness). Passed.

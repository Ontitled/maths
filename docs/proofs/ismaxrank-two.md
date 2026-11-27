# isMaxRank_two — maximal rank of a 2×m×n tensor

Record: `fc-formalconjectures-arxiv-0805-3777-tensorrank-ismaxrank-two`
Status: **proof_sketch** (known result [AS79; JaJa79/Kruskal, via Fri12 (5.13)]; proof structure given, but the pencil-canonical-form step and the sharp lower-bound example are not fully reconstructed here, and no Lean toolchain is available — UNVERIFIED)

## Exact Lean statement

```lean
theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2))
```

with

```lean
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r
```

So two things are needed: every `2 × m × n` tensor has cprank at most
`R := m + min m ⌊n/2⌋`, and some tensor attains `R`.

## Mathematical proof (sketch)

Write a `2 × m × n` tensor as a pair of `m × n` matrices `(A, B)` (the two
slices along the first mode), i.e. a matrix pencil `A + λB`.

**Upper bound.** CP decompositions of the tensor correspond to writing the
pencil as a sum of rank-one pencils. The trivial bound `rank A + rank B ≤ 2m`
is too weak when `n < 2m`. The sharp argument (Atkinson–Stephens) uses the
Kronecker canonical form of the pencil under equivalence
`(A, B) ↦ (PAQ, PBQ)` and simultaneous transformations in the first mode.
The pencil splits into blocks of three kinds: regular blocks (Jordan-type,
from the eigenvalue structure of `B⁻¹A` after reduction), and singular blocks
`L_k`, `L_kᵀ`. A regular block of size `k` costs at most `k` rank-one terms
beyond the baseline, while singular blocks of total "length" `ℓ` cost
`⌈ℓ/2⌉`-type contributions; summing over blocks with `Σ (block heights) = m`
and `Σ (block widths) = n` gives total cost at most
`m + min(m, ⌊n/2⌋)`. The `⌊n/2⌋` comes from singular blocks consuming two
columns per extra term; the cap `min m` from the trivial `2m` bound.

**Lower bound.** The bound is attained, e.g. by pencils built from a single
nilpotent Jordan-type block structure: take `A = [I_m | 0]` and `B` a
companion/shift matrix whose pencil has one regular block of size `m` and
singular part forcing `min(m, ⌊n/2⌋)` extra terms. A flattening argument
(mode-2 flattening has rank `m`, and a dimension count on the space of
rank-one terms whose first-mode factors avoid a hyperplane) shows fewer
terms cannot suffice. For `2 × 2 × 2` the extremal example is the W tensor,
of rank 3 `= 2 + min(2, 1)`.

This is a genuine research-level proof (the Kronecker theory of pencils);
the sketch above identifies the mechanism but is not a complete
reconstruction.

## Lean attempt (UNVERIFIED — not compiled)

No pencil/Kronecker API exists in Mathlib, and `TensorRank.lean` has no
slice-decomposition API for `Holor`. A compiled proof would first need:

- a slice API: `Holor ℂ [2, m, n] ≃ (Fin m → Fin n → ℂ) × (Fin m → Fin n → ℂ)`
  with cprank expressed via pencil decompositions;
- invariance of cprank under mode-wise invertible transformations
  (GL-action), which is also absent;
- the Kronecker canonical form for pencils, or an elementary substitute
  induction on `m` following Atkinson–Stephens.

Skeleton:

```lean
theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  constructor
  · -- attainment: explicit pencil example, flattening lower bound
    sorry
  · -- upper bound: Kronecker block decomposition of the pencil
    sorry
```

Blocker: all three API items above; this is the hardest of the three targets
to formalise.

## Computational check

`verify.py` §2: the formula `m + min m ⌊n/2⌋` matches the known maximal
ranks for `2×2×2, 2×2×3, 2×3×3, 2×3×4, 2×3×5, 2×4×4` (3, 3, 4, 5, 5, 6).
ALS on the W tensor: rank-2 fit residual stays positive (`0.0045`, small
because W has border rank 2), rank-3 fit residual `3.8e-12`. Passed.

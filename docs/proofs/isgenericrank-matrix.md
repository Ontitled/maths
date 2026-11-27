# isGenericRank_matrix — generic rank of an m×n matrix

Record: `fc-formalconjectures-arxiv-0805-3777-tensorrank-isgenericrank-matrix`
Status: **proof_complete_unverified** (complete mathematical proof; Lean attempt written, not compiled — no Lean toolchain on this VM)

## Exact Lean statement

```lean
theorem isGenericRank_matrix (m n : ℕ) : IsGenericRank [m, n] (min m n)
```

with

```lean
def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r
```

`Holor ℂ [m, n]` is the space of complex m×n matrices (functions on the index
type), with the product topology, and `Holor.cprank` is the CP rank: the least
`r` such that the tensor is a sum of `r` decomposable tensors. For 2-tensors
this is the ordinary matrix rank.

## Mathematical proof

Let `r = min m n`.

Degenerate cases. If `m = 0` or `n = 0` the space `Holor ℂ [m, n]` has a
single element, the zero tensor. Take `U = univ`: it is open and dense, and
the zero tensor has cprank `0 = min m n`. From now on `m, n ≥ 1`.

Let `U` be the set of matrices of rank exactly `r`, equivalently the set of
matrices having at least one nonzero `r × r` minor.

1. **Every matrix in U has cprank r.** For a 2-tensor, a decomposition into
   decomposable tensors `a ⊗ b` is exactly a sum of rank-one matrices, so
   CP rank equals matrix rank: a matrix of rank `r` is a sum of `r` rank-one
   matrices (e.g. from a rank factorisation `A = BC` with `B` m×r and `C`
   r×n), and no sum of fewer rank-one matrices has rank `r`, since rank is
   subadditive and each rank-one summand contributes at most 1. Hence
   `cprank A = rank A = r` on `U`.

2. **U is open.** `U` is the union, over all choices of `r` rows and `r`
   columns, of the sets `{A : det A_{I,J} ≠ 0}`. Each determinant is a
   polynomial in the entries, hence continuous for the product topology, so
   each such set is open (preimage of `ℂ ∖ {0}`), and a union of open sets
   is open.

3. **U is dense.** Let `A` be any matrix and `ε > 0`. Let `E` be the matrix
   with `1`s in positions `(i, i)` for `i ≤ r` and `0`s elsewhere. The
   function `t ↦ det((A + tE)_{I,J})` for `I = J = {1, …, r}` is a
   polynomial in `t` of degree exactly `r` (leading coefficient `1`), so it
   has only finitely many roots. Choosing `t` with `0 < |t| < ε` avoiding
   those roots gives a matrix within `ε` of `A` (in the product topology,
   entrywise) lying in `U`. Hence every neighbourhood of `A` meets `U`.

Therefore `U` is a dense open set on which cprank is constantly `min m n`,
i.e. `IsGenericRank [m, n] (min m n)`. ∎

## Lean attempt (UNVERIFIED — not compiled)

The proof needs two bridge facts that are not in the visible API surface of
`TensorRank.lean` and would have to be built (or located in Mathlib) first:

- **Bridge 1 (cprank = matrix rank for 2-tensors).** An equivalence
  `Holor ℂ [m, n] ≃ Matrix (Fin m) (Fin n) ℂ` under which `Holor.cprank`
  corresponds to `Matrix.rank`. Mathlib has `Matrix.rank` and
  `Matrix.rank_le_card_height` / `Matrix.rank_le_card_width`, but no
  `Holor`-to-`Matrix` rank bridge was found in the repository.
- **Bridge 2 (minor characterisation).** `rank A = min m n` iff some maximal
  minor is nonzero. Mathlib has `Matrix.rank_eq_card_height_iff` style
  results for square/full-rank cases, but the rectangular maximal-minor
  characterisation needs assembling.

Skeleton against those bridges:

```lean
theorem isGenericRank_matrix (m n : ℕ) : IsGenericRank [m, n] (min m n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Set.univ, isOpen_univ, dense_univ, fun T _ => by
      simp [cprank_eq_zero_iff]⟩  -- [0, n] space is a singleton; T = 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Set.univ, isOpen_univ, dense_univ, fun T _ => by
      simp [cprank_eq_zero_iff]⟩
  -- U := matrices with a nonzero maximal minor
  refine ⟨{T | ∃ I J, (minor T I J) ≠ 0}, ?_, ?_, ?_⟩
  · -- open: union of preimages of ℂ ∖ {0} under continuous minor maps
    sorry
  · -- dense: perturb by t • E, polynomial in t has finitely many roots
    sorry
  · -- on U, cprank = Matrix.rank = min m n (Bridge 1 + Bridge 2)
    sorry
```

Blockers for a compiled proof: Bridge 1 and Bridge 2 above; the `HolorIndex`
plumbing to even state `minor T I J`; and continuity of determinant as a
function on `Holor ℂ [m, n]` under the scoped topology instance.

## Computational check

`verify.py` §1: random complex matrices of sizes 1×5, 3×3, 4×7, 6×2 all have
rank `min m n`; a rank-1 5×5 matrix perturbed by `10⁻⁶` and `10⁻³` noise
becomes rank 5 (density sanity). Passed.

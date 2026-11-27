# Textbook proofs batch 3 — Borwein + Bugeaud

Lean file: `BorweinBugeaud.lean` (namespace `Batch3`). It compiles with
`lake env lean BorweinBugeaud.lean` in
`~/workspace/maths-solving/lean-toolchain/mathlib-test/` (Lean 4.33.1,
targeted imports only, no `import Mathlib`). No `sorry`/`admit` anywhere.

The definitions `digitSeq`, `IsNormalInBase`, `IsRichInBase`,
`IsEquidistributed`, and `IsEquidistributedModuloOne` are copied verbatim
from FormalConjecturesForMathlib so the statements below match the corpus
records exactly.

## Per-problem status

| Corpus ID | Status | Axioms |
|---|---|---|
| `fc-formalconjectures-books-bugeauddistributionmoduloone-normalandrich-isrichinbase-iff-dense` | **proved** (`isRichInBase_iff_dense`) | propext, Classical.choice, Quot.sound |
| `fc-formalconjectures-books-bugeauddistributionmoduloone-normalandrich-isnormalinbase-iff-isequidistributedmoduloone` | **proved** (`isNormalInBase_iff_isEquidistributedModuloOne`) | propext, Classical.choice, Quot.sound |
| `fc-formalconjectures-books-borweinsineseries-borwein-sine-series` | **partial: proved reduction + conditional theorem** (`borwein_term_le`, `borwein_sine_series_of_majorant_summable`) | propext, Classical.choice, Quot.sound |

## Bugeaud: rich iff dense (proved)

Key lemmas:

- `digitSeq_shift`: the digits of `b^i * x` are the digits of `x` shifted by `i`.
- `floor_eq_blockVal_iff`: for `y ∈ [0,1)`, `⌊b^k y⌋₊` equals a block value
  iff the first `k` digits of `y` are that block (induction via
  `⌊b^{k+1} y⌋₊ = b⌊b^k y⌋₊ + digit`).
- `block_occurs_iff`: a block occurs at position `i` iff
  `{b^i ξ} ∈ [m/b^k, (m+1)/b^k)` where `m` is the block value.

Rich → dense: given a target point and `ε`, pick `k` with `b^{-k} < min ε (1/2)`,
take the first `k` digits of the target, use richness to place that block in
`ξ`; both fractional parts then lie in one interval of length `b^{-k}`, and
`AddCircle.norm_coe_eq_abs_iff` converts this to circle distance `< ε`.

Dense → rich: for a block of value `m`, density at the interval midpoint
`(m + 1/2)/b^k` with radius `1/(2b^k)` gives `i` with
`{b^i ξ} ∈ (m/b^k, (m+1)/b^k)`, hence the block occurs at `i`. The circle
distance is unwound via `AddCircle.norm_eq` (the `round` representative).

## Bugeaud: normal iff equidistributed (proved)

Equidistributed → normal: block frequency at value `m` is the frequency of
`{b^i ξ} ∈ [m/b^k, (m+1)/b^k)`, which is the closed-interval frequency minus
the single-endpoint frequency. Equidistribution gives `b^{-k}` for the first
and `0` for the second (apply it to `[t, t]`).

Normal → equidistributed: for `[c, d] ⊆ [0, 1]` and level `k`, let
`A⁻ = [⌈c b^k⌉, ⌊d b^k⌋)` and `A⁺ = {m < b^k : m ≤ d b^k, c b^k < m + 1}`.
Block counts give `Σ_{A⁻} ≤ #{i < n : {b^i ξ} ∈ [c, d]} ≤ Σ_{A⁺}`, each block
frequency tends to `b^{-k}` (normality applied to the digit block of `m`,
using `blockVal_digitsOf`), and `|A⁺| - |A⁻|` contributes at most `2b^{-k}`
of slack: `|A⁻| ≥ (d-c)b^k - 2`, `|A⁺| ≤ (d-c)b^k + 2`. Choosing
`2b^{-k} < ε/2` squeezes the frequency to `d - c`.

## Borwein sine series (partial — conditional)

Exact formalization checked: `Summable fun n : ℕ+ => ((2/3 + 1/3 * sin n)^n) / n`.
All terms are nonnegative (base in `[1/3, 1]`), so this is absolute
convergence of a positive series; the difficulty is only the terms with
`sin n` near `1`.

Proved in Lean:

- `borweinDelta n`: signed distance from `n` to the nearest `(4k+1)π/2`;
  `|borweinDelta n| ≤ π` and `sin n = cos (borweinDelta n)`.
- `borwein_term_le`:
  `((2/3 + (1/3) sin n)^n)/n ≤ exp(-(2/(3π²)) · n · δₙ²)/n`,
  using `cos δ ≤ 1 - 2δ²/π²` (`Real.cos_le_one_sub_mul_cos_sq`) and
  `1 - t ≤ exp(-t)`.
- `borwein_sine_series_of_majorant_summable`: summability of the majorant
  implies the Borwein series converges (`Summable.of_nonneg_of_le`).

Not proved: summability of the majorant itself. That is the step that needs
an effective irrationality measure for `π` (the corpus docstring cites
arXiv:2007.11017; the known bound `μ(π) < 7.11` plus a counting argument
over near-maximal terms). Mathlib currently has only `irrational_pi`, no
finite irrationality-measure bound, so the unconditional theorem is out of
reach of the present library. The conditional theorem isolates exactly the
missing input; nothing here claims the unconditional result.

## Verification

```
$ lake env lean BorweinBugeaud.lean   # exit 0, no sorry
'Batch3.isRichInBase_iff_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'Batch3.isNormalInBase_iff_isEquidistributedModuloOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Batch3.borwein_sine_series_of_majorant_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Nothing was pushed to GitHub; `~/workspace/ontitled-maths` was not modified.

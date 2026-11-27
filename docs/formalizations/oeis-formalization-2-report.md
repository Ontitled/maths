# OEIS formalization batch 2 + A000010 proof — report

All Lean code is **UNVERIFIED**: no Lean toolchain is installed in this
workspace, so nothing below has been compiled. Nothing was pushed to GitHub
and `~/workspace/ontitled-maths` was not modified.

## Per-item summary

### A000010 — Irwin totient identity (`oeis-a000010-3-9e0591b4900b`)

- Full mathematical proof written (eliminate `c`, bijection with
  `(ZMod n)ˣ`, count by `φ(n)`).
- Complete Lean 4 proof attempt: `triples`/`tripleCount` definitions,
  `unitOfEq`/`unitOfTriple`/`tripleOfUnit` maps, both inverse lemmas, and
  the main theorem via `Finset.card_bij'` + `ZMod.card_units_eq_totient`.
  No `sorry`. Expected compile-pass work is limited to Mathlib lemma names
  (`ZMod.val_natCast_of_lt`, `ZMod.natCast_zmod_val`,
  `ZMod.natCast_zmod_eq_zero_iff_dvd`, `Units.ne_zero`), product-projection
  indices in `mem_triples`, and the `set`-folding in `tripleOfUnit_mem` —
  each flagged in the file's compile-pass checklist.
- File: `oeis-a000010-irwin-totient-proof.md`.

### A000033 — ménage divisibility (`oeis-a000033-1-f6f694a47899`)

- Restated with the necessary domain `n ≥ 1` (the `a(0) = 0` extension
  fails at `p = 3`).
- Lean statement drafted using Wilson's sum in division-free integer form
  (`ℕ → ℤ`), avoiding polynomial machinery. Statability debt: a bridge
  lemma identifying the sum with the hit-polynomial coefficient
  `T(n, n-2)`.
- Proof realism: moderate — termwise mod-`p` reduction (Lucas + factorial
  congruences) is the natural route; prior computation verified
  `p ≤ 1000`, `n + 2p ≤ 10000` with no counterexample.
- File: `oeis-a000033-menage-divisibility.md`.

### A000041 — partition numbers never perfect powers (`oeis-a000041-2-b8efafc1de9d`)

- Lean statement drafted via `Nat.card (Nat.Partition n)`; statable
  cleanly with no bridge lemma needed, and no lower bound on `n` required.
- Proof realism: very low. Hard open problem (even "never a perfect
  square" is open); known congruence machinery controls `p(n)` modulo one
  prime power at a time. Agent work should be limited to computation and
  background congruences.
- File: `oeis-a000041-partition-perfect-powers.md`.

## Recommendations

1. Compile the A000010 proof first once a Lean toolchain exists; it is the
   only complete proof in this batch and the fixes are localized.
2. For A000033, prove the Wilson-sum bridge lemma before attempting the
   congruence, so the proof effort targets the certified OEIS sequence.
3. Do not spend proof effort on A000041; keep it as a statement-coverage
   record only.

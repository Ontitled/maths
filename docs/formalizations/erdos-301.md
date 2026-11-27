# Erdős 301 — formalization draft

Topic: Unit fractions; largest subset with no Egyptian-type relation.

Source: https://www.erdosproblems.com/301 (statement fetched 2026-11-27; metadata status open/unformalized, no prize).

## Verdict

Statable cleanly.

`Good A` says there is no `a ∈ A` and finite `B ⊆ A` with `a ∉ B` and `∑ b ∈ B, 1/b = 1/a` in `ℚ`; using a finset `B` encodes distinctness of the `b_i` and of `a`. The particular question is exactly `f(N)/N → 1/2`. Debts: show the `sSup` defining `f` is attained (the card set is nonempty and bounded by `N`) before using `f` as a maximum in proofs.

## Lean draft

Compile-checked as a statement-only file in `mathlib-test` (Lean 4.33.1, targeted imports; exit 0 with `sorry` warnings only).

```lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Basic
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Finset

namespace Maths.Erdos301

/-- `A` has no solution to `1 / a = ∑ b ∈ B, 1 / b` with `a ∈ A`, `B ⊆ A`,
and `a ∉ B`. Nonempty `B` is implicit since the empty sum is `0`. -/
def Good (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ B : Finset ℕ, B ⊆ A → a ∉ B →
    (∑ b ∈ B, (1 : ℚ) / b) ≠ 1 / a

/-- Size of the largest good subset of `{1, ..., N}`. -/
noncomputable def f (N : ℕ) : ℕ :=
  sSup {m | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ Good A ∧ A.card = m}

/-- Erdős 301, particular question. STATEMENT ONLY (`sorry`). -/
theorem erdos_301_half :
    Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end Maths.Erdos301
```

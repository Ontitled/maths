# Erdős 278 — formalization draft

Topic: Covering systems; maximum/minimum covered density.

Source: https://www.erdosproblems.com/278 (statement fetched 2026-11-27; metadata status open/unformalized, no prize).

## Verdict

Definition + minimum theorem statable; maximum value open-ended.

Density is computed over one period `lcm A`, which equals the natural density for a periodic union of residue classes. Simpson's result settles the second question: the all-equal choice (represented by all residues `0`; translation gives the same density for any common residue) minimizes density, with the inclusion–exclusion value stated separately. The first question asks for the value of `maxDensity`, so it is a value question rather than a single proposition. Debts: periodicity/translation lemmas for `density`, and nonemptiness/boundedness lemmas showing the real `sSup` in `maxDensity` is attained.

## Lean draft

Compile-checked as a statement-only file in `mathlib-test` (Lean 4.33.1, targeted imports; exit 0 with `sorry` warnings only).

```lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs

open Finset

namespace Maths.Erdos278

/-- Period of the covering system determined by moduli `A`. -/
def period (A : Finset ℕ) : ℕ := A.lcm id

/-- Density of integers covered by congruences `x ≡ a n (mod n)` for `n ∈ A`,
computed over one period. Only the values `a n % n` matter. -/
noncomputable def density (A : Finset ℕ) (a : ℕ → ℕ) : ℚ :=
  ((Finset.range (period A)).filter
    (fun x => ∃ n ∈ A, x % n = a n % n)).card / period A

/-- Maximum density over all choices of residues. The set of densities is
finite (numerators are bounded by the period), so the supremum is attained;
determining its value is the open-ended part of the problem. -/
noncomputable def maxDensity (A : Finset ℕ) : ℝ :=
  sSup {d | ∃ a : ℕ → ℕ, (density A a : ℝ) = d}

/-- Simpson's theorem (known): the all-equal choice minimizes the covered
density. STATEMENT ONLY (`sorry`). -/
theorem erdos_278_minimum_all_equal :
    ∀ A : Finset ℕ, A.Nonempty → (∀ n ∈ A, 0 < n) →
      ∀ a : ℕ → ℕ, density A (fun _ => 0) ≤ density A a := by
  sorry

/-- Inclusion–exclusion value of the all-equal density (known). STATEMENT
ONLY (`sorry`). -/
theorem erdos_278_all_equal_density :
    ∀ A : Finset ℕ, A.Nonempty → (∀ n ∈ A, 0 < n) →
      density A (fun _ => 0) =
        ∑ S ∈ A.powerset.filter (fun S => S.Nonempty),
          (-1 : ℚ) ^ (S.card + 1) / S.lcm id := by
  sorry

end Maths.Erdos278
```

# Erdős 177 — formalization draft

Corpus ID: `erdos-177`. Metadata: status open, formalized no, prize no, tags discrepancy / arithmetic progressions.

## Source statement (erdosproblems.com)

Find the smallest $h(d)$ such that the following holds. There exists a function $f : \mathbb{N} \to \{-1,1\}$ such that, for every $d \ge 1$, $\max_{P_d} |\sum_{n \in P_d} f(n)| \le h(d)$, where $P_d$ ranges over all finite arithmetic progressions with common difference $d$.

Known bounds on the page: $h(d) \ll d!$ (Cantor–Erdős–Schreiber–Straus), $h(d) \le d^{8+\epsilon}$ for every $\epsilon>0$ (Beck), $h(d) \gg d^{1/2}$ (Roth), and $h(d) \to \infty$ (van der Waerden).

## Precise restatement

For a signing $f$ and difference $d \ge 1$, let $\mathrm{disc}(f,d)$ be the supremum of $|\sum_{n\in P} f(n)|$ over all finite APs $P$ of positive integers with difference $d$ (possibly $\infty$). A bound function $h$ is feasible if one signing satisfies $\mathrm{disc}(f,d) \le h(d)$ for all $d$ simultaneously. The problem asks for the pointwise smallest feasible $h(d)$ and its growth, currently known only between $d^{1/2}$ and $d^{8+\epsilon}$ up to constants.

## Lean statement draft

Compile-checked in `mathlib-test/Erdos177.lean` (exit 0; `sorry` warnings only). STATEMENT ONLY.

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset

namespace Maths.Erdos177

/-- A finite arithmetic progression of positive integers with common
difference `d` (arbitrary finite length, arbitrary start `a ≥ 1`). -/
def IsAPWithDiff (P : Finset ℕ) (d : ℕ) : Prop :=
  ∃ a m, 1 ≤ a ∧ P = (Finset.range m).image (fun i => a + i * d)

/-- Discrepancy of a signing `f` at difference `d`: supremum of `|sum|`
over all finite APs with difference `d` (possibly `∞`). -/
noncomputable def disc (f : ℕ -> ℤ) (d : ℕ) : ENNReal :=
  ⨆ (P : Finset ℕ) (_ : IsAPWithDiff P d), ((∑ n ∈ P, f n).natAbs : ENNReal)

/-- A bound function `h` is feasible if a single signing works for every
difference simultaneously with `disc f d ≤ h d`. -/
def Feasible (h : ℕ -> ENNReal) : Prop :=
  ∃ f : ℕ -> ℤ, (∀ n, f n = 1 ∨ f n = -1) ∧ ∀ d, disc f d ≤ h d

/-- The optimal bound `h(d)`: pointwise infimum over feasible bound
functions. Nonemptiness of the feasible set (Beck's construction) is a lemma
owed before this infimum is used as a genuine optimum. The problem asks to
determine this quantity's growth. -/
noncomputable def hOpt (d : ℕ) : ENNReal :=
  ⨅ (h : ℕ -> ENNReal) (_ : Feasible h), h d

/-- Roth-type lower bound target (known). STATEMENT ONLY (`sorry`). -/
theorem erdos_177_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d -> ENNReal.ofReal (c * Real.sqrt d) ≤ hOpt d := by
  sorry

/-- Beck-type upper bound target (known). STATEMENT ONLY (`sorry`). -/
theorem erdos_177_upper :
    ∀ ε : ℝ, 0 < ε -> ∃ C : ℝ, ∀ d, 1 ≤ d ->
      hOpt d ≤ ENNReal.ofReal (C * (d : ℝ) ^ (8 + ε)) := by
  sorry

end Maths.Erdos177
```

## Assessment

- **Statability:** The definition is statable cleanly in `ENNReal`: `disc` as an `iSup` over AP finsets, `Feasible` capturing the single-signing simultaneity, `hOpt` as the pointwise `iInf` over feasible bound functions. Note the per-difference infimum `⨅ f, disc f d` would **not** be source-faithful, since it allows a different signing for each `d`; the draft avoids that.
- **Lemmas owed:** nonemptiness of the feasible set (Beck's construction gives a signing with all `disc f d` finite), before the `iInf` is a genuine optimum; attainment questions (whether the infimum is achieved by one signing) are part of the problem's fine print.
- **Corpus handling:** Store as definition plus bound targets (Roth lower, Beck upper, both known), not as a single theorem: "find the smallest `h(d)`" is a growth-determination problem.
- **Proof realism:** Determining the exact growth is open research-level discrepancy theory.

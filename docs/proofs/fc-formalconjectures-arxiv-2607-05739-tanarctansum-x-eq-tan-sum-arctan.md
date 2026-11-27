# x_eq_tan_sum_arctan — $x_n$ is the tangent of the arctangent sum

- Corpus id: `fc-formalconjectures-arxiv-2607-05739-tanarctansum-x-eq-tan-sum-arctan`
- Source: `FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean` (commit f606af1)
- Status: **proof_complete_unverified** (complete mathematical proof + Lean attempt below; no Lean checker was run — Lean/elan is not installed on this VM)

## Exact Lean statement

```lean
theorem x_eq_tan_sum_arctan (n : ℕ) (hn : 1 ≤ n) :
    (x n : ℝ) = Real.tan (∑ k ∈ Finset.Icc 1 n, Real.arctan k)
```

with `A`, `B`, `x` as in the `x_succ` file.

## Mathematical proof

Let $S_n = \sum_{k=1}^n \arctan k$ and $R_n = \prod_{k=1}^n \sqrt{1+k^2} > 0$.
We prove the pair of identities

$$A_n = R_n \cos S_n, \qquad B_n = R_n \sin S_n \tag{*}$$

by induction on $n$. For $n = 1$: $A_1 = B_1 = 1$, $R_1 = \sqrt 2$, and
$\cos(\arctan 1) = \sin(\arctan 1) = 1/\sqrt 2$.

Inductive step: write $m = n+1$, $S_{n+1} = S_n + \arctan m$,
$R_{n+1} = R_n\sqrt{1+m^2}$. Using
$\cos(\arctan m) = 1/\sqrt{1+m^2}$ and $\sin(\arctan m) = m/\sqrt{1+m^2}$
with the angle-addition formulas,

$$R_{n+1}\cos S_{n+1} = R_n\bigl(\cos S_n - m \sin S_n\bigr) = A_n - mB_n = A_{n+1},$$
$$R_{n+1}\sin S_{n+1} = R_n\bigl(\sin S_n + m \cos S_n\bigr) = B_n + mA_n = B_{n+1},$$

where the last equalities are the recurrences from $Z_{n+1} = Z_n(1+im)$
(see the `x_succ` proof).

Finally, $A_n \neq 0$ (the mod-3 lemma in the `x_succ` proof:
$A_n \not\equiv 0 \pmod 3$), so $\cos S_n = A_n/R_n \neq 0$ and

$$\tan S_n = \frac{\sin S_n}{\cos S_n} = \frac{B_n/R_n}{A_n/R_n} = \frac{B_n}{A_n} = x_n. \qed$$

## Lean attempt (UNVERIFIED — not compiled)

```lean
open Finset in
theorem A_B_eq_cos_sin (n : ℕ) (hn : 1 ≤ n) :
    (A n : ℝ) = (∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2))
        * Real.cos (∑ k ∈ Finset.Icc 1 n, Real.arctan k)
    ∧ (B n : ℝ) = (∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2))
        * Real.sin (∑ k ∈ Finset.Icc 1 n, Real.arctan k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [A, B, gaussProd, Real.cos_arctan, Real.sin_arctan]
  | succ m hm ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hsum : (∑ k ∈ Finset.Icc 1 (m + 1), Real.arctan k)
        = (∑ k ∈ Finset.Icc 1 m, Real.arctan k) + Real.arctan (m + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hprod : (∏ k ∈ Finset.Icc 1 (m + 1), Real.sqrt (1 + (k : ℝ) ^ 2))
        = (∏ k ∈ Finset.Icc 1 m, Real.sqrt (1 + (k : ℝ) ^ 2))
          * Real.sqrt (1 + ((m + 1 : ℕ) : ℝ) ^ 2) :=
      Finset.prod_Icc_succ_top (by omega) _
    have hsqrt : (0 : ℝ) < Real.sqrt (1 + ((m + 1 : ℕ) : ℝ) ^ 2) := by positivity
    rw [hsum, hprod, Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
    constructor <;> [skip; skip] <;>
      · rw [A_succ m hm, B_succ m hm] -- (only the relevant one fires per goal)
        push_cast
        rw [ihA, ihB]
        field_simp
        ring

theorem x_eq_tan_sum_arctan (n : ℕ) (hn : 1 ≤ n) :
    (x n : ℝ) = Real.tan (∑ k ∈ Finset.Icc 1 n, Real.arctan k) := by
  obtain ⟨hA, hB⟩ := A_B_eq_cos_sin n hn
  have hA0 : (A n : ℝ) ≠ 0 := by exact_mod_cast A_ne_zero n hn
  have hR : (0 : ℝ) < ∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2) := by
    apply Finset.prod_pos
    intro k _
    positivity
  unfold x Real.tan
  rw [Rat.cast_div, hA, hB]
  field_simp
```

Known risks in this attempt (to fix at compile time): the `constructor`
goal-splitting with `A_succ`/`B_succ` applied per-goal (written compactly
above; in practice each goal should rewrite only its own recurrence),
`Real.cos_arctan`/`Real.sin_arctan` normal forms (Mathlib states them as
`Real.cos_arctan (x) : Real.cos (Real.arctan x) = (Real.sqrt (1 + x^2))⁻¹`
and `Real.sin_arctan (x) : Real.sin (Real.arctan x) = x / Real.sqrt (1 + x^2)`,
so `field_simp` must clear the inverse), cast shapes for
`Real.arctan ((m+1 : ℕ) : ℝ)` vs `Real.arctan (m + 1)`, and the final
`Rat.cast_div` step. The mathematical content is complete; these are
elaboration details.

## Computational verification (Python, `verify.py`)

- $\tan(\sum_{k=1}^n \arctan k)$ computed in floating point matches
  $x_n = B_n/A_n$ (exact `Fraction`, then floated) for $1 \le n \le 80$ with
  maximum absolute error $3.7 \times 10^{-12}$.
- Supporting facts verified in the `x_succ` file: $A_n \not\equiv 0 \pmod 3$
  up to $n = 3000$ (so $\cos S_n \neq 0$ and $\tan S_n$ is a genuine
  quotient, not a division-by-zero artifact), and $x_1..x_4 = 1, -3, 0, 4$.

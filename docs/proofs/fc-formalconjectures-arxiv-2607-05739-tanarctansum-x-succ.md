# x_succ — tangent recurrence for $x_n = B_n/A_n$

- Corpus id: `fc-formalconjectures-arxiv-2607-05739-tanarctansum-x-succ`
- Source: `FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean` (commit f606af1)
- Status: **proof_complete_unverified** (complete mathematical proof + Lean attempt below; no Lean checker was run — Lean/elan is not installed on this VM)

## Exact Lean statement

```lean
theorem x_succ (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n)
```

where `gaussProd n = ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)`,
`A n = (gaussProd n).re`, `B n = (gaussProd n).im`, `x n = (B n : ℚ) / (A n : ℚ)`.

## Mathematical proof

Write $Z_n = A_n + iB_n = \prod_{k=1}^n (1+ik)$ and $m = n+1$. Then
$Z_{n+1} = Z_n(1+im)$, so

$$A_{n+1} = A_n - mB_n, \qquad B_{n+1} = B_n + mA_n. \tag{1}$$

The only subtlety is division: in Lean (and in $\mathbb{Q}$-arithmetic with the
$0$-division convention) the claimed identity needs $A_n \neq 0$. Indeed if
$A_n = 0$ then $x_n = 0$, the right side is $m$, while (1) gives
$x_{n+1} = B_n/(-mB_n) = -1/m \neq m$. So we first prove $A_n \neq 0$.

**Lemma ($A_n \not\equiv 0 \pmod 3$).** Group three consecutive factors:
$Z_{n+3} = Z_n (1+(n+1)i)(1+(n+2)i)(1+(n+3)i)$. With
$s_1 = (n+1)+(n+2)+(n+3)$, $s_2$ the pairwise sum, $s_3$ the product, the
three-factor product is $(1-s_2) + (s_1-s_3)i$. Mod 3, the residues of
$n+1,n+2,n+3$ are $0,1,2$ in some order, so $s_1 \equiv 0$, $s_3 \equiv 0$,
$s_2 \equiv 0\cdot1 + 0\cdot2 + 1\cdot2 = 2$. Hence the product is
$\equiv -1 \pmod 3$ in $\mathbb{Z}[i]$, giving
$A_{n+3} \equiv -A_n \pmod 3$. The bases are $A_1 = 1$, $A_2 = -1$,
$A_3 = -10 \equiv 2 \pmod 3$, all nonzero mod 3, so $A_n \not\equiv 0 \pmod 3$
for every $n \ge 1$, and in particular $A_n \neq 0$. ∎

Now divide (1) by $A_n \neq 0$:

$$x_{n+1} = \frac{B_{n+1}}{A_{n+1}} = \frac{B_n + mA_n}{A_n - mB_n}
= \frac{(B_n + mA_n)/A_n}{(A_n - mB_n)/A_n}
= \frac{x_n + m}{1 - m x_n}. \tag{2}$$

(The middle step $(u/c)/(v/c) = u/v$ for $c \neq 0$ also holds in Lean's
division convention when $v = 0$: both sides are then $0$.) This is exactly
the tangent addition formula. ∎

## Lean attempt (UNVERIFIED — not compiled)

```lean
theorem gaussProd_succ (n : ℕ) (hn : 1 ≤ n) :
    gaussProd (n + 1) = gaussProd n * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ := by
  unfold gaussProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem A_succ (n : ℕ) (hn : 1 ≤ n) :
    A (n + 1) = A n - (n + 1 : ℤ) * B n := by
  simp [A, B, gaussProd_succ n hn, GaussianInt.mul_re, GaussianInt.mul_im]
  push_cast
  ring

theorem B_succ (n : ℕ) (hn : 1 ≤ n) :
    B (n + 1) = B n + (n + 1 : ℤ) * A n := by
  simp [A, B, gaussProd_succ n hn, GaussianInt.mul_re, GaussianInt.mul_im]
  push_cast
  ring

/-- Three-step congruence: `A (n+3) ≡ -A n (mod 3)`. -/
theorem A_add_three_zmod (n : ℕ) (hn : 1 ≤ n) :
    (A (n + 3) : ZMod 3) = -(A n : ZMod 3) := by
  -- Expand A_succ/B_succ three times. With m = n+1, the three-factor
  -- product is (1 - s₂) + (s₁ - s₃)i where, in ZMod 3,
  -- s₁ = 0, s₃ = 0, s₂ = 2 (residues of m, m+1, m+2 are 0,1,2).
  have hs1 : ((n + 1) + (n + 2) + (n + 3) : ZMod 3) = 0 := by
    push_cast; ring_nf; decide
  have hs3 : ((n + 1) * (n + 2) * (n + 3) : ZMod 3) = 0 := by
    -- one of three consecutive naturals is divisible by 3
    obtain ⟨k, hk⟩ : ∃ k, (n + 1) * (n + 2) * (n + 3) = 3 * k := by
      interval_cases h : n % 3 <;> omega
    rw [hk]; push_cast; simp
  have hs2 : ((n + 1) * (n + 2) + (n + 1) * (n + 3) + (n + 2) * (n + 3) : ZMod 3) = 2 := by
    push_cast; ring_nf; decide
  rw [show n + 3 = (n + 2) + 1 from rfl, A_succ _ (by omega),
      show n + 2 = (n + 1) + 1 from rfl, A_succ _ (by omega),
      B_succ _ (by omega), A_succ n hn, B_succ n hn]
  push_cast
  linear_combination (A n : ZMod 3) * hs2 + (B n : ZMod 3) * (hs1 - hs3)

theorem A_ne_zero (n : ℕ) (hn : 1 ≤ n) : A n ≠ 0 := by
  have h : (A n : ZMod 3) ≠ 0 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      -- step from m to m+1 needs the three-step lemma plus base cases;
      -- use strong induction on n with the three-step lemma instead:
      sorry -- placeholder: replace with strong-induction version below
  exact fun h0 => h (by rw [h0]; simp)
```

The clean way to finish `A_ne_zero` is strong induction: for $n \ge 4$ apply
`A_add_three_zmod` at $n-3$; bases $n = 1, 2, 3$ by `decide`/`norm_num`
($A_1 = 1$, $A_2 = -1$, $A_3 = -10$). I left the `Nat.le_induction` skeleton
above to show where it goes, but the strong-induction form is the one to use:

```lean
theorem A_ne_zero (n : ℕ) (hn : 1 ≤ n) : A n ≠ 0 := by
  have h : ∀ n, 1 ≤ n → (A n : ZMod 3) ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 4 with hlt | hge
      · interval_cases n <;> decide
      · have h3 := A_add_three_zmod (n - 3) (by omega)
        rw [show n - 3 + 3 = n by omega] at h3
        rw [h3]
        exact neg_ne_zero.mpr (ih (n - 3) (by omega) (by omega))
  exact fun h0 => h n hn (by rw [h0]; simp)

theorem x_succ (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  have hA0 : (A n : ℚ) ≠ 0 := by exact_mod_cast A_ne_zero n hn
  have hA := A_succ n hn
  have hB := B_succ n hn
  unfold x
  rw [hA, hB]
  have key : ((B n : ℚ) + (n + 1) * A n) / (A n : ℚ)
      / (((A n : ℚ) - (n + 1) * B n) / (A n : ℚ))
      = ((B n : ℚ) + (n + 1) * A n) / ((A n : ℚ) - (n + 1) * B n) :=
    div_div_div_cancel_right _ _ hA0
  rw [← key]
  congr 1 <;> field_simp <;> ring
```

Known risks in this attempt (to fix at compile time): exact names/signatures
of `GaussianInt.mul_re`/`mul_im` simp lemmas, `div_div_div_cancel_right`,
cast normalization between `((n+1 : ℕ) : ℤ)` and `(n + 1 : ℤ)`, and the
`linear_combination` certificate in `A_add_three_zmod` (the expansion is
routine but the certificate coefficients may need adjustment).

## Computational verification (Python, `verify.py`)

- $A_n \not\equiv 0 \pmod 3$ for all $1 \le n \le 3000$; mod-3 pattern is
  $1,2,2,2,1,1$ with period 6, matching $A_{n+3} \equiv -A_n$.
- Recurrence $x_{n+1} = (x_n + n+1)/(1 - (n+1)x_n)$ holds exactly (as
  `Fraction`s) for $1 \le n \le 500$.
- $x_1, x_2, x_3, x_4 = 1, -3, 0, 4$, matching the file's test theorem.

# Ménage divisibility proofs — A000033 / A000159

Both conjectures are **proved and compile-verified** in `Menage.lean`
(Lean 4.33.1, targeted imports, no `sorry`/`admit`).

## Results

| Record | Theorem | Compile | Axioms |
|---|---|---|---|
| `oeis-a000033-1-f6f694a47899` | `a33_menage_divisibility`: for `n ≥ 1` and every prime `p`, `p ∣ a(n) + 2a(n+p) + a(n+2p)` | exit 0 | `propext, Classical.choice, Quot.sound` |
| `oeis-a000159-2-f1364a2d3ffc` | `a159_menage_divisibility`: for `n ≥ 3` and every prime `p ≠ 3`, `p ∣ a(n) + 2a(n+p) + a(n+2p)` | exit 0 | `propext, Classical.choice, Quot.sound` |

No `sorryAx` in either axiom list. Both records can move to `solved`.

Verification command:

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd ~/workspace/maths-solving/lean-toolchain/mathlib-test
lake env lean ~/workspace/maths-solving/menage-verify/Menage.lean
```

## Definitions

`a33`/`a159` are the `t^2`/`t^3` coefficients of the ménage hit polynomial
`U_n(t) = ∑ k, c(n,k)(t-1)^k`, with the Kaplansky–Riordan coefficient in
integer form

`c(n,k) = (C(2n-k,k) + C(2n-k-1,2n-2k)) · (n-k)!` for `k ≤ n`,

which equals `(2n/(2n-k))·C(2n-k,k)·(n-k)!` since
`C(2n-k-1,2n-2k) = C(2n-k-1,k-1) = (k/(2n-k))·C(2n-k,k)`.
Computed values match the OEIS terms (A000033 from `n=1`:
`0, 2, 3, 4, 40, 210, …`; A000159 from `n=3`: `2, 8, 20, 152, 994, …`).

## Proof outline

1. Reindex the coefficient sum by `j = n - k`. Modulo `p`, terms with
   `j ≥ p` vanish (`p ∣ j!`), leaving a finite sum over `j < p` of
   `(-1)^(n+j+r) · C(n-j,r) · (C(n+j,2j) + C(n+j-1,2j)) · j!`.
2. Odd `p` (with `r < p`): Lucas's theorem gives
   `C(m+p,2j) = C(m,2j) + Δ(m)` in `ZMod p`, where the defect `Δ` depends
   only on `m % p`; the same holds for the `C(n-j,r)` factor after
   multiplying by the matching factor (the boundary case `n < j` is
   absorbed because the matching factor is then `0`). Hence each summand
   satisfies `T(n+p) + T(n) = -(-1)^n · D` with `D` invariant under
   `n ↦ n+p`, so `T(n) + 2T(n+p) + T(n+2p) = 0` — the antiperiodicity
   operator `(S^p + 1)^2` annihilates every summand.
3. `p = 2`: every binomial factor with lower index `< 4` is periodic mod 2
   with period 4 (two-digit Lucas), so `T(n+4) = T(n)` and the expression
   collapses to `T(n) + T(n+4) = 0` in `ZMod 2`.
4. The `p = 3` exclusion for A000159 is exactly the `r < p` hypothesis in
   step 2 (`r = 3`); for A000033 (`r = 2`) all odd primes work.

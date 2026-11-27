# TanArctanSum compile-fix report

## Result

Both target theorems compile with no `sorry`/`admit` and pass axiom checks.

| Theorem | Corpus id | Compile status | Axioms |
|---|---|---|---|
| `Arxiv.«2607.05739».x_succ` | `fc-formalconjectures-arxiv-2607-05739-tanarctansum-x-succ` | **verified** | `propext`, `Classical.choice`, `Quot.sound` |
| `Arxiv.«2607.05739».x_eq_tan_sum_arctan` | `fc-formalconjectures-arxiv-2607-05739-tanarctansum-x-eq-tan-sum-arctan` | **verified** | `propext`, `Classical.choice`, `Quot.sound` |

Axiom-check output:

```text
'Arxiv.«2607.05739».x_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«2607.05739».x_eq_tan_sum_arctan' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx` appears.

## File and verification

- Final Lean file: `TanArctanSum.lean` in this directory.
- It reproduces the upstream definitions `gaussProd`, `A`, `B`, and `x` in namespace `Arxiv.«2607.05739»`, and states both theorems exactly as upstream.
- Targeted imports only: Gaussian integers, interval big operators, `ZMod`, trigonometric arctan, and interval cases. No `import Mathlib`.
- Verification command, run in `~/workspace/maths-solving/lean-toolchain/mathlib-test/`:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean TanScratch/AxiomCheck.lean
```

`AxiomCheck.lean` was a temporary copy of the final file with `#print axioms` commands appended for both theorems. The final file itself contains no `#print axioms` commands and no `sorry`/`admit` (checked by grep).

## Compile fixes from the wave-1 attempts

- Used `Zsqrtd.re_mul` / `Zsqrtd.im_mul` for Gaussian-integer multiplication components.
- Proved the three-step recurrence for `A (n + 3)` explicitly, then reduced it in `ZMod 3` using finite `decide` identities for the symmetric sums of three consecutive residues.
- Proved `A n ≠ 0` by strong induction with the three-step congruence; base cases `n = 1, 2, 3` by `decide`.
- Fixed the arctangent-sum induction cast shape (`Real.arctan ((m + 1 : ℕ) : ℝ)`), the `n = 1` square-root base case, and the final tangent step via `Real.tan_eq_sin_div_cos` plus cast normalization.

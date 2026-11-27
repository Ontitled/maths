# Textbook-proofs track — report

Scope: 5 targets from the Ontitled/maths corpus (`known_missing_proof`,
FormalConjectures commit f606af1). Lean/elan is not installed on this VM and
no Mathlib install was attempted, per instructions. **Nothing here is
claimed "solved"** — every status below is unverified by a Lean checker.
Computational checks are in `verify.py` (all passed).

## Per-problem status

| Problem | Status | Notes |
|---|---|---|
| `x_succ` (TanArctanSum) | proof_complete_unverified | Complete math proof; key lemma $A_n \not\equiv 0 \pmod 3$ via three-factor grouping $Z_{n+3} \equiv -Z_n \pmod 3$. Full Lean attempt written; lemma-name/cast details need a compile pass. |
| `x_eq_tan_sum_arctan` (TanArctanSum) | proof_complete_unverified | Complete math proof via simultaneous induction $A_n = R_n\cos S_n$, $B_n = R_n\sin S_n$. Lean attempt written; induction-step algebra and `cos_arctan`/`sin_arctan` normal forms need a compile pass. |
| `erdos_1.variants.weaker` | proof_complete_unverified | Complete math proof ($2^n \le nN+1$, $C = 1/3$). The pinned Lean source already contains a full proof of this theorem (no `sorry`); corpus label `known_missing_proof` is the blanket textbook classification. |
| `erdos_1.variants.least_N_3` | proof_complete_unverified | Witness $\{1,2,4\}$; $N=3$ excluded by $1+2=3$. Source already contains a full Lean proof. |
| `erdos_1.variants.least_N_4` | proof_complete_unverified | Witness $\{3,5,6,7\}$; all 15 four-subsets of $\{1..6\}$ collide. Source already contains a full Lean proof (`decide` over `powersetCard`). |

## Computational verification (`verify.py`, all passed)

- TanArctan: $A_n \not\equiv 0 \pmod 3$ for $n \le 3000$ (period-6 pattern
  $1,2,2,2,1,1$); recurrence $x_{n+1} = (x_n+n+1)/(1-(n+1)x_n)$ exact in
  `Fraction`s for $n \le 500$; $\tan(\sum \arctan k)$ matches $x_n$ to
  $3.7\times10^{-12}$ for $n \le 80$.
- Erdős 1: brute-force least $N$ is 4 (card 3, witness $\{1,2,4\}$) and 7
  (card 4, witness $\{3,5,6,7\}$); weaker bound checked on all 2,837
  sum-distinct sets with $N \le 14$, $|A| \le 6$.

## Findings worth acting on

1. **Corpus mislabeling:** the three Erdős targets are already proved in the
   pinned FormalConjectures source — the corpus ingestion marks every
   `textbook` theorem `known_missing_proof` regardless of whether the source
   body is `sorry`. A corpus fix (detect `sorry` in the proof body at
   ingestion) would reclassify these and likely many other textbook records.
2. **Next step for the two TanArctan targets:** compile the attempts in a
   Lean environment (or paste into the AxiomMath/TanArctan formalisation the
   file cites). Expected fixes are mechanical: `GaussianInt.mul_re/mul_im`
   simp lemma names, `div_div_div_cancel_right`, cast normal forms, and the
   `linear_combination` certificate in the mod-3 three-step lemma.
3. The mod-3 lemma ($A_n \neq 0$ for all $n$) is the load-bearing fact for
   both TanArctan targets; it also upgrades the source file's comment that
   $A_n \neq 0$ "holds for every $n \le 3000$" to a proof for all $n$.

## Files

- `fc-formalconjectures-arxiv-2607-05739-tanarctansum-x-succ.md`
- `fc-formalconjectures-arxiv-2607-05739-tanarctansum-x-eq-tan-sum-arctan.md`
- `fc-formalconjectures-erdosproblems-1-erdos-1-variants-weaker.md`
- `fc-formalconjectures-erdosproblems-1-erdos-1-variants-least-n-3.md`
- `fc-formalconjectures-erdosproblems-1-erdos-1-variants-least-n-4.md`
- `verify.py` — computational verification script

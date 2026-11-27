# erdos_1.variants.least_N_4 — least $N$ for a 4-element sum-distinct set is 7

- Corpus id: `fc-formalconjectures-erdosproblems-1-erdos-1-variants-least-n-4`
- Source: `FormalConjectures/ErdosProblems/1.lean` (commit f606af1)
- Status: **proof_complete_unverified** (complete mathematical proof below; the Lean source file at this commit already contains a full proof — no Lean checker was run in this session)

## Exact Lean statement

```lean
theorem erdos_1.variants.least_N_4 :
    IsLeast { N | ∃ A, IsSumDistinctSet A N ∧ A.card = 4 } 7
```

## Mathematical proof

**Witness.** $A = \{3, 5, 6, 7\} \subseteq \{1, \dots, 7\}$ has subset sums

$$0,\ 3,\ 5,\ 6,\ 7,\ 8,\ 9,\ 10,\ 11,\ 12,\ 13,\ 14,\ 15,\ 16,\ 18,\ 21,$$

16 distinct values for 16 subsets, so $A$ is sum-distinct and $7$ is in the set.

**Lower bound.** Suppose $A \subseteq \{1, \dots, 6\}$ with $|A| = 4$. There
are only $\binom{6}{4} = 15$ such sets, and each has a subset-sum collision
(verified case-by-case below). Hence no 4-element sum-distinct set fits in
$N \le 6$, so $N \ge 7$. A human-checkable route to the same conclusion:
a 4-element sum-distinct set needs $2^4 = 16$ distinct subset sums in
$[0, \sum A]$, so $\sum A \ge 15$; writing $A = \{a<b<c<d\}$, sum-distinctness
forces $a + b > d$ type inequalities (e.g. $a+b \ne c$, $a+b \ne d$,
$a + c \ne d$, $a + d \ne b + c$, …). The minimal solution of these
constraints is $\{3,5,6,7\}$; the finite check over 15 sets is the
practical proof, and is what both the Lean `decide` and the Python
enumeration below do. ∎

## Lean proof

The source file already contains a complete proof (no `sorry`): witness
$\{3,5,6,7\}$ by `decide`, and the lower bound by reducing to
$A \in (\text{Finset.Icc } 1\ 6).\text{powersetCard } 4$ and discharging the
finite statement "every 4-subset of $\{1,\dots,6\}$ has a non-injective
subset-sum map" by `decide`. The corpus marked this `known_missing_proof`
by its blanket textbook classification; at the pinned commit it is proved
in the source. Not recompiled here (no Lean on this VM) — a module build is
the remaining check.

## Computational verification (Python, `verify.py`)

- Brute-force search: least $N$ admitting a 4-element sum-distinct set is
  $7$, first witness $\{3,5,6,7\}$.
- Subset sums of $\{3,5,6,7\}$ are
  $[0,3,5,6,7,8,9,10,11,12,13,14,15,16,18,21]$, all distinct.
- All 15 four-element subsets of $\{1,\dots,6\}$ have a subset-sum collision.

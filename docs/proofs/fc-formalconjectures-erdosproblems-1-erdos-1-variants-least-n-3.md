# erdos_1.variants.least_N_3 — least $N$ for a 3-element sum-distinct set is 4

- Corpus id: `fc-formalconjectures-erdosproblems-1-erdos-1-variants-least-n-3`
- Source: `FormalConjectures/ErdosProblems/1.lean` (commit f606af1)
- Status: **proof_complete_unverified** (complete mathematical proof below; the Lean source file at this commit already contains a full proof — no Lean checker was run in this session)

## Exact Lean statement

```lean
theorem erdos_1.variants.least_N_3 :
    IsLeast { N | ∃ A, IsSumDistinctSet A N ∧ A.card = 3 } 4
```

## Mathematical proof

**Witness.** $A = \{1, 2, 4\} \subseteq \{1,2,3,4\}$ has subset sums
$0, 1, 2, 3, 4, 5, 6, 7$ (namely $0, 1, 2, 1{+}2, 4, 1{+}4, 2{+}4, 1{+}2{+}4$),
all distinct. So $4$ is in the set.

**Lower bound.** Suppose $A \subseteq \{1, \dots, N\}$ with $|A| = 3$ is
sum-distinct. If $N \le 2$ then $\{1,\dots,N\}$ has fewer than 3 elements,
impossible. If $N = 3$ then $A = \{1,2,3\}$, but $1 + 2 = 3$ gives two
subsets with the same sum. Hence $N \ge 4$. ∎

## Lean proof

The source file already contains a complete proof (no `sorry`): the witness
$\{1,2,4\}$ is handled by computing the image of the subset-sum map on the
powerset (`by decide` for the powerset enumeration, `Finset.injOn_of_card_image_eq`
for injectivity), and the lower bound by `interval_cases` on $N < 4$ with
cardinality and the $\{1,2,3\}$ collision discharged by `decide`/`aesop`.
The corpus marked this `known_missing_proof` by its blanket textbook
classification; at the pinned commit it is proved in the source. Not
recompiled here (no Lean on this VM) — a module build is the remaining check.

## Computational verification (Python, `verify.py`)

- Brute-force search over all $A \subseteq \{1,\dots,N\}$: least $N$ admitting
  a 3-element sum-distinct set is $4$, first witness $\{1,2,4\}$.
- Subset sums of $\{1,2,4\}$ are exactly $[0,1,2,3,4,5,6,7]$.

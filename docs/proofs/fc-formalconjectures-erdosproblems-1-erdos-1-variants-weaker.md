# erdos_1.variants.weaker — the trivial bound $N \gg 2^n/n$

- Corpus id: `fc-formalconjectures-erdosproblems-1-erdos-1-variants-weaker`
- Source: `FormalConjectures/ErdosProblems/1.lean` (commit f606af1)
- Status: **proof_complete_unverified** (complete mathematical proof below; the Lean source file at this commit already contains a full proof of this theorem — reproduced in substance below — but no Lean checker was run in this session)

## Exact Lean statement

```lean
theorem erdos_1.variants.weaker : ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ)
    (_ : IsSumDistinctSet A N), N ≠ 0 → C * 2 ^ A.card / A.card < N
```

where `IsSumDistinctSet A N` means $A \subseteq \{1, \dots, N\}$ and the
subset-sum map $S \mapsto \sum_{a \in S} a$ on `A.powerset` is injective.

## Mathematical proof

Take $C = 1/3$. Let $A \subseteq \{1,\dots,N\}$ be sum-distinct, $n = |A|$,
$N \ge 1$. If $n = 0$ the left side is $0$ (division by zero in Lean) and
$0 < N$. Assume $n \ge 1$.

There are $2^n$ subsets of $A$, all with distinct sums. Each subset sum is an
integer between $0$ and $nN$ inclusive (a sum of at most $n$ elements, each
$\le N$). Hence

$$2^n \le nN + 1. \tag{1}$$

Therefore
$$\frac{1}{3} \cdot \frac{2^n}{n} \le \frac{nN + 1}{3n} = \frac{N}{3} + \frac{1}{3n} < N,$$
since $\frac{1}{3n} < \frac{2N}{3}$ iff $1 < 2nN$, true as $n, N \ge 1$. ∎

## Lean proof

The source file already contains a complete proof (no `sorry`); it follows
exactly the argument above: `Finset.card_le_card_of_injOn` maps the
$2^{|A|}$ subset sums injectively into `Finset.range (A.card * N + 1)`,
using `Finset.sum_le_card_nsmul` for the bound $\sum_{a\in S} a \le |A| \cdot N$,
then `nlinarith` closes the real inequality with $C = 1/3$. The corpus
ingestion marked this record `known_missing_proof` because it classifies
every `textbook` theorem that way, but at the pinned commit this theorem is
in fact proved in the source. I did not recompile it (no Lean on this VM),
so the status remains *unverified* from this session's standpoint; a
`lake build` of the module is the remaining check.

## Computational verification (Python, `verify.py`)

- Enumerated all sum-distinct sets $A \subseteq \{1,\dots,N\}$ for
  $N \le 14$, $|A| \le 6$: 2,837 sets. For every one, both $2^{|A|} \le |A|N + 1$
  and $\frac{1}{3} 2^{|A|}/|A| < N$ hold (with the $n = 0$ convention).

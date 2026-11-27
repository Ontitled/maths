# Erdős unformalized formalization report

Scope: five open, unformalized Erdős problems from `erdos-unformalized.jsonl`: 62, 84, 112, 122, and 169. Statements were fetched from erdosproblems.com; prize/status/tags were checked against `erdosproblems-src/data/problems.yaml`. All five have metadata status open/unformalized and prize “no”.

All Lean code in this directory is a draft marked UNVERIFIED. No Lean toolchain was run, nothing was pushed to GitHub, and `~/workspace/ontitled-maths` was not modified.

## Verdict table

| Problem | Statability verdict | Main formalization issue | Proof realism |
|---|---|---|---|
| Erdős 62 | Statable now | Fix non-induced vs induced “subgraph”; `ℵ₀` needs a colouring predicate because `chromaticNumber` is only `ℕ∞`-valued | Statement realistic; proof research-level |
| Erdős 84 | Statable cleanly | Add routine lemmas: cycle lengths lie in `Icc 3 n`; range defining `f` is finite | First assertion known but hard to formalize; second open |
| Erdős 112 | Definition statable; exact value not theorem-shaped yet | `sInf` needs a nonemptiness/existence proof; “determine `k(n,m)`” has no known closed form | Existence/bounds formalizable with work; exact determination open |
| Erdős 122 | Statable after convention fixes | Density-one “almost all”, limsup reading, finiteness of shift count, and slow-growth hypothesis must be pinned down | Classification is research-level analytic number theory |
| Erdős 169 | Statable cleanly | Confirm `Set.IsAPOfLengthFree` convention; use `ℝ≥0∞` for `f(k)` before finiteness is proved | Ratio limit open; statement realistic |

## Per-problem summary

### Erdős 62

Formalized as: any two graphs with exact chromatic cardinal `ℵ₁` have a common subgraph of chromatic number `4`, and in the stronger variant a common subgraph of chromatic cardinal `ℵ₀`. The draft reuses `Erdos737.ChromaticNumberAlephOne` and represents the common graph as a subgraph of the first graph with an embedding into the second. The key decision is whether “subgraph” means induced; the draft uses the standard non-induced reading and flags the induced variant.

### Erdős 84

Formalized by defining `cycleLengths G` via closed walks with `Walk.IsCycle`, then `f n` as the cardinality of the set of realized cycle-length sets. The two source assertions become `f =o[atTop] 2^n` and `f n / 2^(n/2) → ∞`. This is the cleanest graph-theory statement of the batch.

### Erdős 112

Formalized the directed Ramsey predicate: every digraph on `k` vertices has an independent `n`-set or an ordered transitive tournament on `m` vertices. The draft defines `k n m` by `sInf`, but explicitly warns that this is only meaningful after proving the defining set is nonempty. Since the problem asks to determine `k(n,m)` and no exact formula is known, the corpus should treat this as a definition plus existence/bound targets rather than a single theorem.

### Erdős 122

Formalized as a classification predicate `Erdos122Property f`: for every positive comparison function `F` with `F n / f n → 0` on a density-one set, the shifted-count ratio is unbounded infinitely often. The draft includes named targets for `τ`, `ω`, `φ`, and `σ`. This is the most convention-sensitive problem in the batch: the source’s “almost all”, slow-growth restriction, and “infinitely many `x`” phrasing all need source-faithful pinning before the statement should graduate.

### Erdős 169

Formalized `f(k)` as an `ℝ≥0∞` supremum of reciprocal sums over positive `k`-AP-free sets, using `Set.IsAPOfLengthFree`, and stated the ratio question against `Erdos138.W`. This is clean and should graduate after a convention check on AP-freeness.

## Recommended corpus handling

- Graduate as statement-ready drafts: Erdős 84 and Erdős 169.
- Graduate after a convention note is attached: Erdős 62 (subgraph meaning) and Erdős 122 (density/limsup/slow-growth conventions).
- Store as definition + targets, not a single theorem: Erdős 112.

## Files

- `erdos-62.md`
- `erdos-84.md`
- `erdos-112.md`
- `erdos-122.md`
- `erdos-169.md`
- `REPORT.md`

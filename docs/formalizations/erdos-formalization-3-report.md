# Erdős unformalized formalization report — batch 3

Scope: five open, unformalized Erdős problems from `erdos-unformalized.jsonl`: 256, 265, 278, 301, and 334. Statements were fetched from erdosproblems.com on 2026-11-27; prize/status/tags were checked against `erdosproblems-src/data/problems.yaml`. All five have metadata status open/unformalized and no prize; 265 is flagged `ambiguous statement`.

Every Lean draft was compile-checked as a statement-only file in `~/workspace/maths-solving/lean-toolchain/mathlib-test/` with targeted imports (Lean 4.33.1, Mathlib cache). All five files compile with exit 0; the only diagnostics are `sorry` warnings on theorem statements. Nothing was pushed to GitHub and `~/workspace/ontitled-maths` was not modified.

## Verdict table

| Problem | Statability verdict | Main formalization issue | Proof realism |
|---|---|---|---|
| Erdős 256 | Definition + targets statable; specific question disproved | `log f(n) ≫ n^c` is false by Belov–Konyagin; `Estimate f(n)` is open-ended; positivity/maximum lemmas owed for `f` | Do not graduate the specific question; store definition + known bounds |
| Erdős 265 | Precise exponent question statable after conventions | Original `how fast` wording is ambiguous/open-ended; require `a n ≥ 2`; write `limsup > 1` with `∃ᶠ` | Statement ready with convention note; proof research-level |
| Erdős 278 | Definition + minimum theorem statable; maximum value open-ended | Density must be identified with periodic density; `maxDensity` needs attainment lemmas; second question already settled by Simpson | Store definition + known minimum theorem; maximum value is a value question |
| Erdős 301 | Statable cleanly | `sSup` maximum-attainment lemma owed for `f` | Statement ready; proof research-level |
| Erdős 334 | Exact optimum + asymptotic targets statable | Positive-summand convention; `sInf` membership/minimality lemma owed for `n ≥ 2` | Statement ready as definition + targets; exact order open |

## Per-problem summary

### Erdős 256

`f n` is the infimum over nondecreasing positive exponent sequences of the maximum modulus of `∏ i, (1 - z ^ a i)` on the unit circle. The specific question `∃ c > 0, log f(n) ≫ n^c` should be flagged false-as-written/disproved: the source page records Belov–Konyagin's bound `log f(n) ≪ (log n)^4`. The remaining task, estimating `f(n)`, is open-ended. Before asymptotic use, prove that `polyMax` is attained as a maximum and that `f n > 0` (the known lower bound `f n > sqrt(2n)` suffices).

### Erdős 265

The original problem is ambiguous and open-ended (`How fast can a_n grow?`). The theorem-shaped residue is the exponent question: can a strictly increasing sequence with both reciprocal series rational satisfy `limsup a_n^(1/2^n) > 1`? The draft indexes from `0`, assumes `a n ≥ 2`, encodes rationality by `HasSum` to rational values, and writes the limsup condition as a fixed `C > 1` exceeded frequently. These conventions are harmless for rationality and for the `> 1` threshold.

### Erdős 278

For moduli `A` and residues `a`, `density A a` counts covered residues modulo `lcm A`, divided by the period. The minimum-density question is settled: the all-equal choice minimizes density, and the inclusion–exclusion formula gives its value. The maximum-density question remains a value problem: `maxDensity` is definable (as a real supremum, attained because there are finitely many residue choices), but determining it is not a single proposition. Periodicity and translation-invariance lemmas are owed.

### Erdős 301

The cleanest statement in the batch. `Good A` forbids `1/a = ∑ b ∈ B, 1/b` for `a ∈ A`, `B ⊆ A`, `a ∉ B`, with finset `B` encoding distinctness. The particular question is `f(N)/N → 1/2`. The only formal debt is proving the `sSup` in `f` is attained.

### Erdős 334

`f n` is defined as the least `y` for which `n` is a sum of two positive `y`-smooth numbers. The exact optimum is statable; the open content is asymptotic. The draft states Balog's known exponent bound and the conjectured `f(n) ≤ n^{o(1)}` in the form `∀ ε > 0`, eventually `f n ≤ n^ε`. Membership/minimality lemmas for the `sInf` are owed for `n ≥ 2`.

## Recommended corpus handling

- Graduate as statement-ready: Erdős 301.
- Graduate after a convention note: Erdős 265 (indexing, `a n ≥ 2`, limsup form), Erdős 334 (positive summands, `n ≥ 2`).
- Store as definition + known targets, not as one open theorem: Erdős 278 (minimum settled; maximum is a value question), Erdős 256 (estimate open-ended).
- Flag false-as-written: the specific Erdős 256 lower-bound question `log f(n) ≫ n^c`.

## Files

- `erdos-256.md`
- `erdos-265.md`
- `erdos-278.md`
- `erdos-301.md`
- `erdos-334.md`
- `REPORT.md`

Compile-checked Lean sources: `~/workspace/maths-solving/lean-toolchain/mathlib-test/Erdos256.lean`, `Erdos265.lean`, `Erdos278.lean`, `Erdos301.lean`, `Erdos334.lean` (all exit 0, `sorry` warnings only).

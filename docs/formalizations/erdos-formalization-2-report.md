# Erdős unformalized formalization report — batch 2

Scope: five open, unformalized Erdős problems from `erdos-unformalized.jsonl`: 129, 132, 176, 177, and 222. Statements were fetched from erdosproblems.com; prize/status/tags were checked against `erdosproblems-src/data/problems.yaml`. All five have metadata status open/unformalized; only 132 carries a prize ($100), and 129 is flagged "ambiguous statement" in the metadata.

Unlike batch 1, every Lean draft here was compile-checked as a statement-only file in `~/workspace/maths-solving/lean-toolchain/mathlib-test/` with targeted imports (Lean 4.33.1, Mathlib cache). All five files compile with exit 0; the only diagnostics are `sorry` warnings on the theorem statements. Nothing was pushed to GitHub and `~/workspace/ontitled-maths` was not modified.

## Verdict table

| Problem | Statability verdict | Main formalization issue | Proof realism |
|---|---|---|---|
| Erdős 129 | Statable, but false as written | Printed bound `R(n;3,r) < C^√n` is disproved by random colouring (`R(n;3,2) ≥ C^n`); intended problem unidentified | Do not graduate; store as ambiguous/false-as-written |
| Erdős 132 | Statable cleanly | Ordered-pair count must be shown even to justify multiplicity `/2` | Statement ready; proof research-level |
| Erdős 176 | Statable after conventions | Round `ck`, `√k` up to integer thresholds; restrict `c ≤ 1`; finiteness of `N(k,l)` via van der Waerden | Statement ready with convention note; bounds research-level |
| Erdős 177 | Definition statable cleanly | `h(d)` must be the pointwise infimum over *feasible* bound functions (one signing for all `d`), not a per-`d` infimum | Store as definition + known bound targets |
| Erdős 222 | Statable as definition + bounds | `Nat.nth` needs infinitude of sums of two squares; `0` included by convention | Store as definition + known bound targets; exact order open |

## Per-problem summary

### Erdős 129

Formalized the printed statement literally: edge colourings as symmetric functions on `Fin N`, `R` via `sInf` over the Ramsey property. The catch is mathematical, not formal: the page itself records Girão's observation that the printed bound is false, since random colourings force `R(n;3,2) ≥ C^n`. The metadata's "ambiguous statement" flag is the right corpus label; the OPEN status concerns Erdős's unidentified intended problem. Recommendation: keep in `needs_statement` with an ambiguity note, or record the printed claim as a disproved statement; do not graduate it as an open conjecture.

### Erdős 132

The cleanest statement of the batch. Rare distances are defined by unordered-pair multiplicity in `[1, |A|]`; the two source questions become `rareCount A ≥ 2` for `|A| ≥ 5` and uniform unboundedness of `rareCount`. The only formal debt is the evenness of the ordered pair count. Ready to graduate.

### Erdős 176

The three exponential-bound questions are theorem-shaped once two conventions are pinned: thresholds `ck` and `√k` are read as integer ceilings (equivalent for integer sums), and `c ≤ 1` (for `c > 1` no finite `N(k, ck)` exists, so the source's "any `c > 0`" cannot be literal). `N(k, l)` is defined by `sInf`; finiteness for `l ≤ k` must be bridged from van der Waerden before the definition is used as a minimum. The "find good upper bounds" request is open-ended and should not be stored as a theorem.

### Erdős 177

`hOpt` is defined source-faithfully: a bound function is feasible when a *single* signing meets it at every difference, and `hOpt d` is the pointwise infimum over feasible bounds, with discrepancy valued in `ENNReal`. The naive per-difference infimum `⨅ f, disc f d` would be a different, weaker quantity and was avoided. Nonemptiness of the feasible set (Beck) is owed. Store as definition plus the known Roth/Beck bound targets.

### Erdős 222

`seq` enumerates sums of two squares via `Nat.nth` (including `0`, per OEIS A001481), `gap` is the consecutive difference, and the known Bambah–Chowla upper bound and Richards limsup lower bound are stated as targets. Infinitude and eventual `seq k > 1` lemmas are owed for API use. "Explore the behaviour" is open-ended; store as definition plus bounds.

## Recommended corpus handling

- Graduate as statement-ready: Erdős 132.
- Graduate after a convention note is attached: Erdős 176 (threshold rounding, `c ≤ 1`).
- Store as definition + targets, not a single theorem: Erdős 177, Erdős 222.
- Hold as ambiguous/false-as-written: Erdős 129.

## Files

- `erdos-129.md`
- `erdos-132.md`
- `erdos-176.md`
- `erdos-177.md`
- `erdos-222.md`
- `REPORT.md`

Compile-checked Lean sources: `~/workspace/maths-solving/lean-toolchain/mathlib-test/Erdos129.lean`, `Erdos132.lean`, `Erdos176.lean`, `Erdos177.lean`, `Erdos222.lean` (all exit 0, `sorry` warnings only).

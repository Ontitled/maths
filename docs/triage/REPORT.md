# OEIS candidate triage audit

Sample: all 26,627 OEIS candidates sorted by `id`; every 200th record starting with the first (positions 1, 201, 401, ...), giving 134 records. Each sampled record was classified from its corpus statement and, where the extracted line was a lead-in/header or truncated, the corresponding OEIS entry context in `~/workspace/oeisdata-src/seq`.

## Precision by confidence tier

| Tier | Sample n | genuine_open | proved_since | disproved | noise | unclear | Precision (genuine_open) |
|---|---:|---:|---:|---:|---:|---:|---:|
| high | 57 | 53 | 1 | 0 | 1 | 2 | 93.0% |
| medium | 59 | 39 | 6 | 2 | 8 | 4 | 66.1% |
| question | 18 | 12 | 0 | 0 | 5 | 1 | 66.7% |
| **All** | **134** | **104** | **7** | **2** | **14** | **7** | **77.6%** |

Applying tier precision to the full corpus counts (high 10,766; medium 11,881; question 3,980) estimates about **20,517** genuine open candidates out of 26,627. This is a sample estimate, not a reclassification of unsampled records.

## Reclassification lists

### proved_since (7)
- `oeis-a002487-1-544f1157d15d` — Entry states Piesk's conjecture is true and gives the reason/link.
- `oeis-a006012-2-e82347be886d` — Entry states Callan's conjecture is correct and gives the permutation interpretation.
- `oeis-a010909-1-210585092aa7` — Entry labels the recurrence a theorem and says it was proved with PtoRv.
- `oeis-a019469-1-78bad17b5956` — Entry marks the characterization conjecture as confirmed.
- `oeis-a079340-1-512dbed44b95` — Entry says Hickerson's formula was proved by Bhatnagar and Krattenthaler.
- `oeis-a177113-2-0dd63d45e94a` — Entry says the conjecture was verified via the stated differential equation for the generating function.
- `oeis-a219529-1-3840813be1da` — Entry explicitly says the recurrence conjecture is true and points to a proof.

### disproved (2)
- `oeis-a001438-2-e95ac18c0a53` — Entry says a(n)>=2 for n>6 disproves Euler's conjecture.
- `oeis-a024813-6-c507b5326ae6` — Entry says Barker's recurrence conjecture is false and gives the failing values.

### noise (14)
- `oeis-a065764-1-aff3f046a54e` — Observation about a repeated prime value with a Goormaghtigh-conjecture link; no new conjecture is stated.
- `oeis-a095280-1-04a098246827` — Cross-reference to another entry for generalizations and conjectures; no conjecture stated here.
- `oeis-a104457-1-2833fc70ed76` — Historical puzzle quotation, not an open conjecture candidate.
- `oeis-a116186-1-977115d75fae` — Conditional remark assuming Schanuel's conjecture; the record is not itself a conjecture.
- `oeis-a138098-1-1033ba44f4e9` — Editorial question about a possible table-reversal error, not a mathematical conjecture.
- `oeis-a167013-1-4ecdbb2f2c0a` — Definitional interpretation of Feretic's terminology, not a conjecture.
- `oeis-a181630-2-51aa23e31c36` — Duplicate-sequence/editorial identification; title already states it duplicates A112310.
- `oeis-a321986-1-052c9d43acb7` — Remark that a quoted formula appears to be missing divisors; not a conjecture/question candidate.
- `oeis-a324037-2-8a4f2bb78db8` — Conditional equivalence assuming the Collatz conjecture; no new conjecture stated.
- `oeis-a329549-1-9e06e32584b2` — Report of a finite search for a question posed at A076933; not itself a conjecture in this entry.
- `oeis-a335435-1-fb05fcfef1bb` — Conditional implication of the prime k-tuples conjecture, not a standalone conjecture.
- `oeis-a340497-1-441872b34834` — Pointer to a conjectured generating function for another sequence; no statement given.
- `oeis-a349954-1-478fcc858ec4` — Parity conclusion derived assuming Collatz termination; not a standalone conjecture.
- `oeis-a361733-1-1be88c731e74` — Vague qualitative observation (chaotic but increasing), not a definite conjecture.

### unclear (7)
- `oeis-a063074-2-777201316bc1` — Approximation is stated only as 'seems close' without a precise asymptotic claim.
- `oeis-a122245-1-168c99b8dfde` — Wolfram-class classification question with applicability left unclear in the entry.
- `oeis-a125312-1-0075da127d15` — Limit statement is too vague/malformed to identify a precise proposition from the entry.
- `oeis-a160120-1-52b7ec120f44` — Extracted line only says the sequence appears related to powers of 2; proposition is not stated in the sampled record.
- `oeis-a205827-2-d5f02b9d16b0` — Asymptotic claim is presented as a graphical 'seems' implication without a precise unresolved statement.
- `oeis-a333574-1-faaf6ab47523` — Conjecture line is incomplete ('Numbers k such that ...') and does not state the claimed relation.
- `oeis-a359702-1-ddb12abcbbe4` — Conditional empirical observation about Fermat primes; entry does not state a precise conjecture.

## Notes

- `genuine_open` includes definite unresolved conjectures/questions and unresolved sequence-value questions; it does not mean the problem is deep or Lean-ready.
- Several medium-tier false positives are resolution comments extracted because they mention a conjecture while proving, confirming, or disproving it.
- Header/lead-in extractions (for example Barker/Wu conjecture blocks) were counted genuine only when the OEIS entry context supplied the actual conjectured formulas/statements.
- Full per-record classifications are in `triage.csv`.

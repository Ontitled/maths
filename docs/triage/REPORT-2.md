# OEIS triage batch 2 — reclassification sweep

## Method

- Corpus: `packages/corpus/data/oeis-conjectures-*.jsonl` (26,627 records).
- Sample: all records sorted by `id`; every 200th starting at zero-based offset 100
  (`records[100::200]`) — 133 records, verified disjoint from batch 1 (`records[0::200]`).
- Each sampled record classified from its corpus statement and, where the extracted
  line was a lead-in/header, truncated, or a resolution comment, the corresponding
  OEIS entry context in `~/workspace/oeisdata-src/seq`.
- `genuine_open` includes definite unresolved conjectures/questions and unresolved
  sequence-value questions; it does not mean deep or Lean-ready.
- Header/lead-in extractions counted genuine only when entry context supplied actual
  conjectured formulas/statements.
- Two classifications rest on external/elementary evidence rather than entry text:
  A030063 (He–Togbé–Ziegler 2019) and A378616 (elementary Fermat-prime argument).
- Full per-record verdicts and reasons: `triage2.csv` (133 rows).

## Tier precision (batch 2)

| Tier | Sample n | genuine_open | proved_since | disproved | noise | unclear | Precision |
|---|---:|---:|---:|---:|---:|---:|---:|
| high | 64 | 52 | 10 | 0 | 1 | 1 | 81.2% |
| medium | 50 | 30 | 7 | 2 | 9 | 2 | 60.0% |
| question | 19 | 18 | 1 | 0 | 0 | 0 | 94.7% |
| **All** | **133** | **100** | **18** | **2** | **10** | **3** | **75.2%** |

Batch 1 comparison: high 93.0%, medium 66.1%, question 66.7%, all 77.6%.

Tier-weighted estimate of genuine open candidates in the full 26,627
(corpus tiers: high 10,766; medium 11,881; question 3,980):

- Batch 2 alone: ≈ **19,647**
- Pooled batches 1+2 (267 records; high 105/121 = 86.8%, medium 69/109 = 63.3%,
  question 30/37 = 81.1%): ≈ **20,092**

## Reclassification lists

Suggested corpus action (parent's call; nothing modified by this agent):
`proved_since` → `known_missing_proof`; `disproved` and `noise` → `archived`.

### proved_since (18)

- `oeis-a000172-4-53f7c194147d` — statement records Sun's conjecture as proved.
- `oeis-a001040-1-c7359717bb75` — open rook tour conjecture proved in Wang and Dong (2026).
- `oeis-a008364-4-b1342ee741b0` — Detlefs' second conjecture recorded as true.
- `oeis-a030063-1-f9070342b0c6` — no Diophantine quintuple: He, Togbé, Ziegler, Trans. Amer. Math. Soc. 371 (2019).
- `oeis-a035263-3-8c4ff6798c6c` — proved by Jean-Paul Allouche, Dec 21 2013.
- `oeis-a049425-1-da74de2d0b65` — entry formula block concludes the conjecture is true.
- `oeis-a071111-1-c5f304db653c` — proved by Herzig.
- `oeis-a082758-1-67f9515db68c` — entry note: the conjecture is true.
- `oeis-a103311-2-f93f53964599` — proved by an autonomous AI agent with a Lean proof (per entry).
- `oeis-a121053-1-7f1f9f063c64` — ratio question answered: exactly half the terms are primes in the limit.
- `oeis-a158509-1-8fe49fdc982d` — entry: the conjecture is true, with proof.
- `oeis-a169598-1-45c17a43beda` — entry: evident, provable as in A169599.
- `oeis-a180346-2-4803f4580fe4` — verified: no other terms.
- `oeis-a345262-1-95b2c73651f8` — Adams' conjecture proven by Quillen.
- `oeis-a349106-1-df578c0efb24` — conjectured by Kurkov, proved by Alekseyev.
- `oeis-a358820-1-fce0aadda957` — entry gives an argument that the sequence is a permutation.
- `oeis-a369871-1-bf3c2ec0419a` — entry: the conjecture is true, with proof.
- `oeis-a378616-1-041b11de3045` — elementary: prime(n)−1 is an even prime power iff prime(n) is a Fermat prime (A159611).

### disproved (2)

- `oeis-a074772-1-557225f97156` — statement explicitly marks the conjecture false.
- `oeis-a218656-3-ee51260a1cf4` — sampled x^8+y^8 / x^16+y^16 analogues have listed small exceptions; the entry's x^2+y^2 and x^4+y^4 positivity conjectures remain open and may warrant a separate record.

### noise (10)

- `oeis-a002071-2-cae6e686241f` — conditional on effective abc.
- `oeis-a005278-1-35e81d4b8b63` — conditional on strong Goldbach.
- `oeis-a045637-1-04d6253c746c` — "Infinite under Bunyakovsky."
- `oeis-a061347-1-c5c814099570` — editorial offset warning.
- `oeis-a124116-1-345467d00e0d` — "Infinite under Dickson's conjecture."
- `oeis-a173817-1-a5f253c3127b` — descriptive Gilbreath mention only.
- `oeis-a201261-1-0cd787a1275f` — "Infinite under Bateman–Horn–Stemmler."
- `oeis-a362465-1-0cce83b657ce` — "Inspired by a conjecture."
- `oeis-a372555-1-fffd39891fbe` — pointer to A372556/A372561.
- `oeis-a384930-1-e8e6be74ea36` — conditional "if the conjectures are true" note.

### unclear (3, no reclassification suggested)

- `oeis-a096858-2-84eed797db5a` — "in some sense optimal" is not a precise proposition.
- `oeis-a338052-1-3de7bfe211f6` — competing approximations, no precise proposition.
- `oeis-a339769-1-0262a960011f` — "appears linear/quadratic," no precise asymptotic claim.

## Notes

- Mixed record kept genuine: `oeis-a080441-2-19bd407f7f41` — the original 2n−1 digit
  conjecture is false, but the sampled line states the refined 2^(n−1)+1 digit
  conjecture, verified only to a(12).
- Medium-tier false positives remain dominated by resolution comments and
  "infinite under X" conditional remarks extracted because they mention a conjecture.
- No files in `~/workspace/ontitled-maths` were modified; nothing was pushed.

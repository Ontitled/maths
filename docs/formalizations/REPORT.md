# OEIS formalization report

Three OEIS conjecture candidates were restated precisely, checked against the
OEIS source terms, and drafted as Lean 4 statements (statement only, proofs
left as `sorry`; no Lean toolchain is installed in this workspace, so the
drafts are uncompiled). Nothing was pushed to GitHub and
`~/workspace/ontitled-maths` was not modified.

## Per-conjecture summary

### A000006 — successive prime square roots (`oeis-a000006-1-69b8010e3e34`)

- Restated as: for `a_n = ⌊√p_n⌋`, `a_{n+1} ≤ a_n + 1` for all `n ≥ 1`.
- This is equivalent to Legendre's conjecture (a prime strictly between
  `k²` and `(k+1)²` for every `k ≥ 1`); the equivalence is a provable bridge
  lemma, stated separately in the Lean draft.
- Edge check: all 71 local OEIS terms match `⌊√p_n⌋`; gaps are 0/1 and
  values 1–18 are all attained.
- Statable cleanly with Mathlib's `Nat.nth` and `Nat.sqrt`; no missing
  definitions. Proof attempt: not realistic (open since the 18th century).

### A000010 — Irwin's totient triple count (`oeis-a000010-3-9e0591b4900b`)

- Restated as: for `n > 1`, `φ(n) = #{(a,b,c) ∈ [1,n]³ : n·c = a·b + 1}`.
- Python check: identity holds for all `n = 2..500`; brute-force triple
  counting agrees for `n = 2..60`; `n = 1` fails (count 0 vs `φ(1) = 1`),
  confirming `n > 1` is necessary.
- Proof outline: `c` is forced by `(a, b)`; solutions correspond to
  `a·b ≡ -1 (mod n)`, i.e. units `a` with the unique partner `b ≡ -a⁻¹`;
  there are `φ(n)` of them.
- Status correction: OEIS now records this as proved (Fried, 2025). The
  corpus record should move from open candidate to theorem target.
- Statable cleanly with `Nat.totient`; Lean proof realistic and recommended
  as the first real proof target.

### A000001 — Conway–Dietrich–O'Brien gnu iteration (`oeis-a000001-1-9abae18abfd6`)

- Restated as: for every `n ≥ 1`, some iterate `gnu^[k](n) = 1`, where
  `gnu(n)` counts isomorphism classes of groups of order `n`. (`n = 0` is
  excluded; OEIS's prepended `a(0) = 0` is not part of the conjecture.)
- Edge check: from the 94 local terms, every `1 ≤ n ≤ 93` reaches 1 within
  3 steps; `64 → 267` leaves the excerpt, and the OEIS `a(p·q)` formula
  gives `gnu(267) = 1`. Iterates can increase (`32 → 51`), so no naive
  descent exists.
- Statable only with new infrastructure: a `gnu` definition (drafted via
  group laws on `Fin n` modulo relabeling), a finiteness lemma, and a bridge
  lemma to abstract group isomorphism classes. Proof attempt: not realistic
  (open; depends on finite-group enumeration).

## Files

- `oeis-a000006-legendre.md`
- `oeis-a000010-irwin-totient.md`
- `oeis-a000001-gnu-iteration.md`
- `REPORT.md` (this file)

## Recommendations

1. Reclassify the A000010 record as proved/theorem target and attempt the
   Lean proof first — it is the only one of the three with a realistic proof.
2. Formalize A000006's statement plus the Legendre equivalence bridge lemma;
   do not attempt the conjecture itself.
3. For A000001, invest only in the `gnu` definition and sanity values
   (`gnu 1 = 1`, `gnu 4 = 2`, `gnu 8 = 5`) if statement coverage is wanted;
   the conjecture is out of proof range.

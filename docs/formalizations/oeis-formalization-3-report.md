# OEIS formalization batch 3

Three OEIS conjecture candidates were restated precisely, drafted in Lean 4,
and compile-checked in `~/workspace/maths-solving/lean-toolchain/mathlib-test/`
(targeted imports only). Nothing was pushed to GitHub and
`~/workspace/ontitled-maths` was not modified.

## Per-conjecture summary

### A000139 — parity / odd Fibbinary (`oeis-a000139-1-b350bcd27e0c`) — PROVED

- Restated as: `a(n) = 2·(3n)!/((2n+1)!·(n+1)!)` is odd iff `n` is odd with
  no two consecutive binary `1`s (the A022341 odd Fibbinary numbers).
- Proof: Legendre digit-sum formula gives
  `v₂(a(n)) = s₂(n) + s₂(n+1) - s₂(3n)`; a binary-induction characterization
  of `s₂(3n) = s₂(n) + s₂(n+1)` finishes it. Integrality of `a(n)` is proved
  via `a(n) = 2·C(3n,n) - 8·C(3n,n-1) + C(3n,n+1)`.
- Lean: `A000139.lean` compiles exit 0 with no `sorry`;
  `#print axioms` shows only `[propext, Classical.choice, Quot.sound]`.
- Recommendation: reclassify the corpus record to `solved` on push.

### A000166 — subfactorial perfect powers (`oeis-a000166-1-bfb168871b46`)

- Restated as: for `n > 2`, `numDerangements n` is a perfect power
  (`x^m`, `x ≥ 2`, `m ≥ 2`) iff `n = 4`.
- Statable cleanly with Mathlib's `numDerangements`; no bridge needed.
  Statement file compiles with `sorry` (statement-only draft).
- Proof realism: very low (open exponential-Diophantine problem).

### A000159 — ménage divisibility (`oeis-a000159-2-f1364a2d3ffc`)

- Restated as: for `n ≥ 3` and prime `p ≠ 3`,
  `p ∣ a(n) + 2·a(n+p) + a(n+2p)` with `a(n)` defined by the
  Kaplansky–Riordan coefficient sum; values match OEIS and the `p = 3`
  exception is genuine (`n = 4` fails mod 3).
- Statable self-contained; a bridge lemma to the polynomial-coefficient
  definition of `A058087(n, n-3)` is still owed. Statement file compiles
  with `sorry`.
- Proof realism: moderate — an antiperiodicity congruence
  `a(n+p) ≡ -a(n) (mod p)` via Lucas/factorial periodicity would suffice.

## Files

- `A000139.lean` (complete proof), `oeis-a000139-parity-fibbinary.md`
- `A000166.lean` (statement, `sorry`), `oeis-a000166-subfactorial-perfect-powers.md`
- `A000159.lean` (statement, `sorry`), `oeis-a000159-menage-divisibility.md`
- `REPORT.md` (this file)

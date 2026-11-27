# OEIS A000001 — Conway–Dietrich–O'Brien gnu iteration

Corpus ID: `oeis-a000001-1-9abae18abfd6`

OEIS statement (Conway, Dietrich & O'Brien, 2008): iterating
`gnu(n) = a(n)`, the number of groups of order `n`, always ends in 1s:
`n → gnu(n) → gnu²(n) → ... → 1, 1, 1, ...`.

## Precise restatement

Let `gnu(n)` be the number of isomorphism classes of finite groups of order
`n`, for `n ≥ 1`. The conjecture is:

> For every `n ≥ 1`, there exists `N` such that for all `k ≥ N`,
> `gnu^[k](n) = 1`, where `gnu^[k]` is the k-fold iterate.

Since `gnu(1) = 1` (only the trivial group), "ultimately consists of 1s" is
the same as "some iterate equals 1".

Edge cases checked against OEIS terms:

- Domain: OEIS prepends `a(0) = 0`, but order-0 groups do not exist; the
  conjecture is about `n ≥ 1`. At `n = 0` the iterates would stay at 0, so
  `n = 0` must be excluded.
- `n = 1` is already at the fixed point.
- Using the 94 terms in the local OEIS file (`n = 0..93`), every starting
  value `1 ≤ n ≤ 93` reaches 1 in at most 3 steps, with one table-only
  exception: `gnu(64) = 267`, which lies outside the excerpt. The OEIS
  formula `a(p·q) = 1` when `gcd(p, q-1) = 1` gives `gnu(267) = gnu(3·89) = 1`,
  so `64 → 267 → 1` as well.
- Iterates can increase before falling (e.g. `32 → 51 → 1`,
  `48 → 52 → 5 → 1`), so there is no naive descent on `n`.

## Lean 4 statement draft

Statement only; proof intentionally left as `sorry`. Not compiled (no Lean
toolchain in this workspace). Mathlib has no ready-made "number of groups of
order n", so `gnu` is defined via group laws on `Fin n` modulo relabeling.
Two definition-level obligations are marked: the setoid laws for
relabeling-isomorphism, and the identification of these classes with
isomorphism classes of abstract groups of order `n`.

```lean
import Mathlib

namespace Maths.OEIS.A000001

/-- A group law on the fixed carrier `Fin n`. -/
structure GroupLaw (n : ℕ) where
  one : Fin n
  mul : Fin n → Fin n → Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one

/-- Two group laws are isomorphic if a relabeling of `Fin n` transports one
    to the other. -/
def GroupLawIso {n : ℕ} (G H : GroupLaw n) : Prop :=
  ∃ e : Fin n ≃ Fin n,
    e G.one = H.one ∧
    (∀ x y, e (G.mul x y) = H.mul (e x) (e y)) ∧
    (∀ x, e (G.inv x) = H.inv (e x))

/-- Setoid of group laws modulo isomorphism.
    The equivalence-relation proof is a definition obligation (provable:
    identity, inverse, and composition of relabelings). -/
instance groupLawSetoid (n : ℕ) : Setoid (GroupLaw n) where
  r := GroupLawIso
  iseqv := by sorry

/-- `gnu n`: number of isomorphism classes of groups of order `n`, via laws
    on `Fin n`. Requires the bridge lemma that these classes biject with
    isomorphism classes of abstract groups of cardinality `n`, and a
    finiteness lemma so that `Nat.card` is the intended count. -/
noncomputable def gnu (n : ℕ) : ℕ :=
  Nat.card (Quotient (groupLawSetoid n))

/-- Conway–Dietrich–O'Brien conjecture (statement only):
    every orbit of `gnu` reaches 1. -/
theorem gnu_iterates_reach_one :
    ∀ n, 0 < n → ∃ N, ∀ k, N ≤ k → gnu^[k] n = 1 := by
  sorry

end Maths.OEIS.A000001
```

## Assessment

- **Statable cleanly?** Only with new infrastructure. The statement above is
  statable, but `gnu` needs three pieces Mathlib does not provide off the
  shelf:
  1. the setoid/quotient construction (routine but real work),
  2. a finiteness lemma for `GroupLaw n` (embed into the finite type of
     operation triples; proof fields are irrelevant by proof irrelevance),
  3. the bridge lemma identifying law-classes on `Fin n` with isomorphism
     classes of abstract groups of order `n` (transport along a bijection
     `G ≃ Fin n`; Mathlib's `MulEquiv` and structure-transport API help, but
     the counting identification must be built).
  A bundled-`Group (Fin n)` formulation is an alternative, but counting
  instances up to transport has the same bridge-lemma cost.
- **Missing definitions:** `gnu` itself, plus the finiteness and bridge
  lemmas above. Sanity values (`gnu 1 = 1`, `gnu 2 = 1`, `gnu 4 = 2`,
  `gnu 8 = 5`) should be proved as statement-validation checks.
- **Proof attempt realistic?** No. The conjecture is open (OEIS still lists
  it as conjectured in 2026) and sits on top of finite-group enumeration,
  where `gnu(2^e)` grows roughly like `exp(Θ(e³))` — iterates can increase,
  and no general descent or cycle-exclusion argument is known. Formalizing
  the statement is worthwhile; attempting a proof is not realistic.

# A000010 compile-fix report

## Result

`A000010.lean` compiles cleanly (exit 0, ~4.4s) with no `sorry`.

Axiom check:

```
'Maths.OEIS.A000010.irwin_totient_triple_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`; only the standard axioms.

## What was slow

Not any declaration. The original file began with `import Mathlib`, and on
this VM (1.5 CPU / 6 GB) loading the full Mathlib olean graph thrashes the
page cache: the stuck process had read ~13 GB from disk with only ~40 s of
CPU time after 10 minutes. The proof itself elaborates in ~1 s once imports
are loaded.

Fix: import only the needed modules:

```lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
```

With these, the full file compiles in ~4.5 s.

## Proof fixes

1. `ZMod.natCast_zmod_eq_zero_iff_dvd` does not exist in Mathlib 4.33.1;
   replaced with `ZMod.natCast_eq_zero_iff`.
2. `exact_mod_cast h` failed to close `↑(n * c) = ↑(a * b + 1)` from
   `h : n * c = a * b + 1`; replaced with `rw [h]`.
3. In `tripleOfUnit_unitOfTriple`, `rw [h1, h2]` failed because after
   `show` the goal contains the unfolded `.val` terms, not the
   `(tripleOfUnit …).1` projections. Added `ha'`/`hb'` restating `h1`/`h2`
   in `.val` form (definitionally equal, accepted by `exact`-style
   ascription) and rewrote with those.
4. Replaced the single `nlinarith` (for `a * b + 1 ≤ n * n`) with two
   `Nat.mul_lt_mul_of_pos_*` steps plus `omega`, so no linarith import is
   needed.

The mathematical argument is unchanged: triples ↔ `(ZMod n)ˣ` via
`Finset.card_bij'`, then `ZMod.card_units_eq_totient`.

## Verification

- `lake env lean A000010.lean` → exit 0, 0 errors (only style linter
  warnings about `haveI`).
- `#print axioms Maths.OEIS.A000010.irwin_totient_triple_count` →
  `[propext, Classical.choice, Quot.sound]`.

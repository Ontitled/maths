# Statement fidelity review — batch 3 (flagship problems)

Scope: seven flagship `statement_review` records. Each Lean statement was
compared with its canonical source statement, including the definitions it
depends on (`AdmitsLieGroupStructure`, `HasMeromorphicContinuation`,
`bsdQuotient` and its period/regulator/Tamagawa/Sha ingredients, the
Navier–Stokes solution structures, `SmoothConjectureFor`, and the
complexity-class definitions in `FormalConjecturesForMathlib`).

## Verdict table

| Problem | Verdict | Graduate? | Difficulty | Key reason |
|---|---|---:|---:|---|
| Hilbert–Smith | Faithful | Yes | 10/10 | Locally compact group, jointly continuous faithful action, connected finite-dimensional Hausdorff manifold; missing Hausdorff hypothesis on `G` is forced by the faithful action. |
| Weak BSD (number field) | Needs fix | No | 10/10 | Bundles a *global meromorphic* Hasse–Weil continuation; DD2010 Conjecture 2.1(1) asserts only analytic continuation to `s = 1` plus the order equality. |
| Strong BSD (number field) | Needs fix | No | 10/10 | Same continuation bundling. The quotient normalization itself (global period, non-normalised regulator, finite Tamagawa product, `√|disc K|`, squared torsion) matches DD2010/LMFDB. |
| Navier–Stokes (A), ℝ³ | Faithful | Yes | 10/10 | Matches Fefferman (A): `ν > 0`, smooth divergence-free decaying initial data, `f ≡ 0`, PDE + incompressibility + initial condition + smoothness on `ℝ³ × [0,∞)` + uniformly bounded energy. |
| Smooth Poincaré, dim 4 | Faithful | Yes | 10/10 | Smooth homotopy 4-spheres are diffeomorphic to `𝕊⁴`; Hausdorff hypothesis present; compactness/second-countability follow from the homotopy equivalence, so their absence is not a divergence. |
| P ≠ NP | Faithful | Yes | 10/10 | Standard verifier definition of NP; encodings are linearly equivalent to bitstring length, so the polynomial-time classes are the canonical ones. |
| NP ≠ coNP | Faithful | Yes | 10/10 | `coNP` is defined by complementation of languages, matching the canonical definition. |

## Summary

Five of the seven statements pass the fidelity gate unchanged. The two BSD
statements are mathematically coherent but stronger than their cited source:
both assert a global meromorphic continuation of `L(E/K, s)` where
DD2010 Conjecture 2.1 asserts analytic continuation to `s = 1`. That extra
assertion is the weak Hasse–Weil conjecture, which the corpus already tracks
separately. Fix by replacing the global continuation clause with analytic
continuation to a connected open set containing `{Re s > 3/2}` and `1`
(equivalently: keep the order/leading-coefficient assertions and cite the
Hasse–Weil record for existence of the continuation), or relabel the records
as "BSD + Hasse–Weil". No other statement needs a fix; none is degenerate.

All seven are flagship-hard: graduation means "statement is faithful and
claimable", not that an agent proof is realistic.

## Files

- `hilbert-smith.md`
- `weak-bsd.md`
- `strong-bsd.md`
- `navier-stokes-r3.md`
- `smooth-poincare-4.md`
- `p-ne-np.md`
- `np-ne-conp.md`

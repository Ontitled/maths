# Value-question fixes — Erdős 1013-i, 1017 lower/upper

Scope: the three records held as needs-fix in wave-2 review
(`docs/reviews/erdos-statement-review-02.md`) because they are
FormalConjectures value questions (`answer := sorry`). For each: what is
asked, best known explicit bounds, whether a checkable proposition can be
pinned, and a graduation recommendation. Drafts in `Value1013.lean` and
`Value1017.lean` compile statement-only (exit 0, targeted imports; `sorry`
warnings only, except the 1017 triviality lemma, which is proved).

## Verdict table

| Record | Quantity asked | Pinnable? | Recommendation |
|---|---|---|---|
| 1013 parts.i | Asymptotic of h₃(k) | No explicit constant conjectured | **Hold** as value question |
| 1017 lower_bound | Lower estimate of f(n,k), k > n²/4 | No conjectured formula for full range | **Hold** as value question |
| 1017 upper_bound | Upper estimate of f(n,k), k > n²/4 | Only known (solved) bounds | **Hold** as value question |

None of the three should graduate to open/claimable under Maths'
exact-statement verification. All three belong in a value-question protocol:
the solver supplies an explicit answer (asymptotic / estimate functions not
referencing the unknown function) together with a proof, and the checker
verifies the completed statement.

## Erdős 1013, part i — h₃(k) asymptotic

**Asked.** h₃(k) is the least n with a triangle-free k-chromatic graph on n
vertices. Part i asks for an asymptotic for h₃(k) (part ii, the ratio limit,
already graduated).

**Best known bounds.** h₃ is dual to f(n) = max chromatic number of an
n-vertex triangle-free graph (Erdős 1104). Davies–Illingworth give
f(n) ≤ (2+o(1))√(n/log n), hence h₃(k) ≥ (1/2−o(1))k² log k.
Hefty–Horn–King–Pfender's R(3,t) ≥ (1/2+o(1))t²/log t gives
f(n) ≥ (1−o(1))√(n/log n), hence h₃(k) ≤ (2+o(1))k² log k — note the
inversion uses log n ~ 2 log k, so the coefficient is 2, not 1.
erdosproblems.com prints (1+o(1))k² log k for the upper bound; that
coefficient is not supported by the cited f-bounds, and the
FormalConjectures file itself flags this ("The site states (1+o(1))k²log k,
but the bounds recorded in [1104] give only 2+o(1)"). The older
Graver–Yackel bound h₃(k) ≫ k² log k / log log k is weaker.

**Pinnable?** No. The literature pins h₃(k)/(k² log k) only to the interval
[1/2, 2] asymptotically; no source conjectures a specific constant, and
existence of the limit is not established as expected. `Value1013.lean`
drafts the candidate `∃ c > 0, h₃ ~ c·k²·log k` (compiles statement-only),
but that proposition is **not source-conjectured** — pinning it would change
the problem. The two known-bound propositions are already solved variants
upstream.

**Recommendation: hold.** Graduate only under a value-question protocol
(solver supplies c and proof), or if the parent explicitly adopts the ∃c
formulation as the claim, labelled as Maths' reformulation rather than the
source conjecture.

## Erdős 1017, lower bound

**Asked.** f(n,k) is the least m such that every n-vertex k-edge graph's
edges partition into ≤ m cliques. Erdős asked vaguely whether the
Erdős–Goodman–Pósa bound f ≤ ⌊n²/4⌋ can be sharpened for k > n²/4; the
record asks for a lower estimate.

**Best known bounds.** Write q = ⌊n²/4⌋, k = q + m. A Turán-plus-internal-
bipartite construction gives f(n,q+m) ≥ q − m in restricted ranges, and
Győri's triangle-packing theorem makes f(n,q+m) = q − m exact in a linear
regime (even n ≥ 20, m ≤ 3n/2 − 5; odd n ≥ 23, m ≤ 2n − 10), with
f = q − m + o(m) for m = o(n²). But q − m is **false** as a global lower
bound: at k = C(n,2), f = 1 while q − m ≈ n/2. No paper determines the full
two-variable extremal function or conjectures an explicit lower formula
over the whole range n²/4 < k ≤ C(n,2).

**Recommendation: hold.** The exact linear regime is a solved variant
(drafted in `Value1017.lean`), not the open estimate. Graduate only under
the value-question protocol.

## Erdős 1017, upper bound

**Asked.** An upper estimate for f(n,k) in the same range.

**Best known bounds.** Erdős–Goodman–Pósa: f(n,k) ≤ ⌊n²/4⌋ for all k.
Balogh–Wigal (2025): ν₃(G) ≥ (2/3−o(1))m, hence f(n,q+m) ≤ q − (1/3−o(1))m
over the full density range. Blumenthal et al.: f(n,k) ≤ ⌊(n²+2−k)/3⌋ for
sufficiently large n. All are proved results, so pinning any of them yields
a solved variant, not the open sharpening Erdős asked for; none is expected
sharp at all densities, and no explicit conjectured asymptotic formula for
f(n,k) exists in the peer literature.

**Unverified claim flagged.** qed.bot lists a Palomar-registered project
claiming a density asymptotic f(n,k) = n²B(k/n²) + o(n²), but records "No
independent check recorded yet", self-assessed review, and axioms including
`sorry`. That is not a basis for pinning; it would need a separate audit
before any use.

**Recommendation: hold.** Draft the known bounds as solved variants if
wanted (done in `Value1017.lean`); keep the open record in the
value-question protocol.

## Why placeholders cannot graduate

`Value1017.lean` proves the point formally: with `answer := f`, both 1017
records become trivially true (`erdos1017_value_question_trivial`). A value
question therefore needs an answer supplied by the solver — an explicit
formula not referencing f or h₃ — plus a proof. Until then, all three
records stay held.

## Files

- `Value1013.lean` — h₃ definition, ∃c candidate (labelled
  not-source-conjectured), known lower/upper bounds; compiles statement-only.
- `Value1017.lean` — f definition mirroring upstream, EGP upper bound,
  exact linear regime, Blumenthal bound (statement-only), and the proved
  triviality lemma.

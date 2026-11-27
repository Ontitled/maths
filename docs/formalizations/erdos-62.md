# Erdős Problem 62 — common subgraph of two ℵ₁-chromatic graphs

- Corpus id: `erdos-62`
- Source: https://www.erdosproblems.com/62
- Metadata: open, unformalized, prize: no; tags: graph theory.

## Precise restatement

Let `G₁` and `G₂` be (possibly infinite) simple graphs whose chromatic cardinal is exactly `ℵ₁`: each is colourable with `ℵ₁` colours but not with countably many colours. Must there exist a graph `H` with chromatic number `4`, or even with chromatic cardinal `ℵ₀`, such that `H` occurs as a subgraph of both `G₁` and `G₂`?

Here “subgraph” is read in the usual non-induced sense: an injective adjacency-preserving copy. If the intended reading is induced subgraph, the embedding condition below should be strengthened from adjacency-preservation to adjacency-reflection as well.

The finite-collection variant asks the same for any finite family of `ℵ₁`-chromatic graphs.

## Lean draft (UNVERIFIED)

```lean
import FormalConjectures.ErdosProblems.«737»

open SimpleGraph

namespace Erdos62

/-- Chromatic cardinal `ℵ₀`: countably colourable, but not finitely colourable. -/
def ChromaticNumberAlephZero {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G.Coloring ℕ) ∧ ∀ n : ℕ, IsEmpty (G.Coloring (Fin n))

/-- `H`, a subgraph of `G₁`, also embeds as a (not necessarily induced) subgraph of `G₂`. -/
def EmbedsInto {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} (H : G₁.Subgraph)
    (G₂ : SimpleGraph V₂) : Prop :=
  ∃ f : H.verts → V₂, Function.Injective f ∧
    ∀ ⦃x y : H.verts⦄, H.coe.Adj x y → G₂.Adj (f x) (f y)

/-- Erdős Problem 62, four-colour version. UNVERIFIED. -/
theorem erdos_62.four {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h₁ : Erdos737.ChromaticNumberAlephOne G₁)
    (h₂ : Erdos737.ChromaticNumberAlephOne G₂) :
    ∃ H : G₁.Subgraph, H.coe.chromaticNumber = 4 ∧ EmbedsInto H G₂ := by
  sorry

/-- Erdős Problem 62, `ℵ₀` version. UNVERIFIED. -/
theorem erdos_62.alephZero {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h₁ : Erdos737.ChromaticNumberAlephOne G₁)
    (h₂ : Erdos737.ChromaticNumberAlephOne G₂) :
    ∃ H : G₁.Subgraph, ChromaticNumberAlephZero H.coe ∧ EmbedsInto H G₂ := by
  sorry

end Erdos62
```

## Statability assessment

**Verdict: statable with existing FormalConjectures infrastructure, after fixing the subgraph convention.**

- `Erdos737.ChromaticNumberAlephOne` already encodes exact chromatic cardinal `ℵ₁` in the same style as Erdős 594/737/110.
- Mathlib’s `SimpleGraph.chromaticNumber` is an `ℕ∞`-valued finite/infinite invariant, so it handles `= 4` but cannot distinguish `ℵ₀` from `ℵ₁`; the `ℵ₀` case needs the colouring-predicate definition above.
- The main formalization choice is non-induced vs induced subgraph. The draft uses non-induced embeddings. An induced version is equally statable by replacing `EmbedsInto` with an induced embedding predicate.
- Universe note: the draft is universe-polymorphic in the two vertex types and represents the common graph as a subgraph of `G₁`, avoiding a third existential vertex type.
- Proof realism: not realistic as an agent proof target now; this is infinite graph theory/set-theoretic combinatorics. Statement formalization is realistic.

# Erdős Problem 112 — directed Ramsey number for independent sets vs transitive tournaments

- Corpus id: `erdos-112`
- Source: https://www.erdosproblems.com/112
- Metadata: open, unformalized, prize: no; tags: graph theory, Ramsey theory; OEIS field recorded as “possible”.

## Precise restatement

For positive integers `n` and `m`, let `k(n,m)` be the least `k` such that every directed graph on `k` vertices contains either:

- an independent set of `n` vertices, meaning no directed edge in either direction between distinct chosen vertices; or
- a transitive tournament on `m` vertices, meaning vertices `v₀, …, v_{m-1}` such that for all `i < j`, the edge `vᵢ → vⱼ` is present and `vⱼ → vᵢ` is absent.

Determine `k(n,m)`.

This is a “determine the value” problem rather than a single conjectured identity. The formalizable content is the definition of `k(n,m)`, its existence/finiteness, and known bounds; an exact closed form is not presently available to state as a theorem.

## Lean draft (UNVERIFIED)

```lean
import Mathlib

namespace Erdos112

/-- A set of `n` vertices with no directed edge in either direction between distinct vertices. -/
def HasIndependentSet {V : Type*} (D : Digraph V) (n : ℕ) : Prop :=
  ∃ S : Finset V, S.card = n ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D.Adj x y ∧ ¬ D.Adj y x

/-- A transitive tournament on `m` vertices, presented by an ordering of its vertices. -/
def HasTransitiveTournament {V : Type*} (D : Digraph V) (m : ℕ) : Prop :=
  ∃ v : Fin m → V, Function.Injective v ∧
    ∀ i j : Fin m, i < j → D.Adj (v i) (v j) ∧ ¬ D.Adj (v j) (v i)

/-- The directed Ramsey property defining `k(n,m)`. -/
def RamseyProperty (n m k : ℕ) : Prop :=
  ∀ D : Digraph (Fin k), HasIndependentSet D n ∨ HasTransitiveTournament D m

/-- The least `k` with the directed Ramsey property. Meaningful once nonemptiness is proved. -/
noncomputable def k (n m : ℕ) : ℕ :=
  sInf {k : ℕ | RamseyProperty n m k}

/-- Existence/finiteness target for the directed Ramsey number. UNVERIFIED. -/
theorem erdos_112.exists (n m : ℕ) : ∃ k : ℕ, RamseyProperty n m k := by
  sorry

/-- Known special-case bound recorded on the source page. UNVERIFIED. -/
theorem erdos_112.k_n_3_le (n : ℕ) : k n 3 ≤ n ^ 2 := by
  sorry

end Erdos112
```

## Statability assessment

**Verdict: definition statable; exact determination is not yet a theorem-shaped target.**

- Mathlib/FormalConjectures already use `Digraph` and tournament language, so the basic objects are available.
- The ordered-vertex definition of a transitive tournament avoids needing a separate induced-subdigraph API.
- The main caveat is `sInf`: in `ℕ`, `sInf ∅ = 0`, so `k` is only the intended Ramsey number after proving the defining set is nonempty. A production formalization should prove `erdos_112.exists` first or package `k` with that proof.
- Because the problem asks to determine `k(n,m)` and no exact formula is known, the corpus should store this as a definition plus bound/existence targets, not as one open theorem with a missing RHS.
- Proof realism: existence follows from Ramsey-type bounds but is still a nontrivial formalization; exact determination is open research.

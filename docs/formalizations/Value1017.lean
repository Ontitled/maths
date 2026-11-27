import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card

namespace Value1017

open SimpleGraph

/-- Mirrors FormalConjectures' `IsCliqueEdgePartition`. -/
def IsCliqueEdgePartition {V : Type*} (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ s ∈ P, 2 ≤ s.card ∧ G.IsClique (s : Set V)) ∧
  ∀ u v : V, G.Adj u v → ∃! s, s ∈ P ∧ u ∈ s ∧ v ∈ s

/-- Least uniform clique-partition bound, as upstream. -/
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ G : SimpleGraph (Fin n), Set.ncard G.edgeSet = k →
    ∃ P : Finset (Finset (Fin n)), IsCliqueEdgePartition G P ∧ P.card ≤ m}

/-- Known upper bound (Erdős–Goodman–Pósa 1966): a solved variant, not the open estimate. -/
theorem erdos1017_known_upper_egp (n k : ℕ) : f n k ≤ n * n / 4 := by
  sorry

/-- Known exact linear-excess regime (Győri packing, via Balogh–Wigal): a solved variant. -/
theorem erdos1017_known_exact_linear_even (n m : ℕ) (hn : 20 ≤ n) (heven : Even n)
    (hm : 1 ≤ m) (hm' : 2 * m + 10 ≤ 3 * n) :
    f n (n * n / 4 + m) = n * n / 4 - m := by
  sorry

/-- Known large-n upper bound (Blumenthal et al.): a solved variant. -/
theorem erdos1017_known_upper_blumenthal :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → k ≤ n.choose 2 → f n k ≤ (n * n + 2 - k) / 3 := by
  sorry

/-- Why the placeholder cannot graduate: with `answer := f` the "estimate"
    is trivially true, so a value question needs an explicit formula
    not referencing `f`, supplied and proved by the solver. -/
theorem erdos1017_value_question_trivial :
    ∃ answer : ℕ → ℕ → ℕ, ∀ n k : ℕ, k ≤ n.choose 2 → n * n < 4 * k →
      answer n k ≤ f n k ∧ f n k ≤ answer n k := by
  exact ⟨f, fun n k _ _ => ⟨le_rfl, le_rfl⟩⟩

end Value1017

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Group.AddCircle

open Filter Topology

namespace Bugeaud06Batch4

section Construction

variable (f : ℕ → ℕ)

/-- Length of the first `k` blocks: block `k` has `k + 1` elements. -/
def N (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (i + 1)

lemma N_zero : N 0 = 0 := rfl

lemma N_succ (k : ℕ) : N (k + 1) = N k + (k + 1) := Finset.sum_range_succ _ _

lemma le_N (k : ℕ) : k ≤ N k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [N_succ]; omega

lemma N_mono : Monotone N :=
  monotone_nat_of_le_succ fun k => by rw [N_succ]; omega

/-- The block containing index `n`. -/
def block (n : ℕ) : ℕ := Nat.findGreatest (fun k => N k ≤ n) n

lemma N_block_le (n : ℕ) : N (block n) ≤ n :=
  Nat.findGreatest_spec (P := fun k => N k ≤ n) (m := 0) (Nat.zero_le n) (by rw [N_zero]; exact Nat.zero_le n)

lemma block_le (n : ℕ) : block n ≤ n := Nat.findGreatest_le n

lemma lt_N_block_succ (n : ℕ) : n < N (block n + 1) := by
  by_contra h
  push_neg at h
  have hle : block n + 1 ≤ n := le_trans (le_N _) h
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle h

lemma block_mono : Monotone block := by
  intro a b hab
  by_contra h
  push_neg at h
  exact Nat.findGreatest_is_greatest h (le_trans (block_le a) hab)
    (le_trans (N_block_le a) hab)

lemma block_eq {k n : ℕ} (h1 : N k ≤ n) (h2 : n < N (k + 1)) : block n = k := by
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h3 : N (k + 1) ≤ N (block n) := N_mono h
    exact absurd (le_trans h3 (N_block_le n)) (not_le.mpr h2)
  · by_contra h
    push_neg at h
    exact Nat.findGreatest_is_greatest h (le_trans (le_N k) h1) h1

/-- The maximum of `f` on block `k`. -/
def F (k : ℕ) : ℕ := (Finset.range (N (k + 1))).sup f

lemma le_F {k n : ℕ} (h : n < N (k + 1)) : f n ≤ F f k :=
  Finset.le_sup (Finset.mem_range.mpr h)

/-- The starting point of block `k`. -/
def s : ℕ → ℕ
  | 0 => F f 0
  | k + 1 => max (s k + (k + 1)) (F f (k + 1))

lemma F_le_s (k : ℕ) : F f k ≤ s f k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

lemma N_le_s (k : ℕ) : N k ≤ s f k := by
  induction k with
  | zero => simp [N]
  | succ k ih =>
    have h : s f k + (k + 1) ≤ s f (k + 1) := le_max_left _ _
    rw [N_succ]
    omega

lemma s_succ_ge (k : ℕ) : s f k + (k + 1) ≤ s f (k + 1) := le_max_left _ _

/-- The offset of block `k`: `s k = N k + o k`. -/
def o (k : ℕ) : ℕ := s f k - N k

lemma o_mono : Monotone (o f) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold o
  have h1 := s_succ_ge f k
  have h2 := N_le_s f k
  have h3 := N_le_s f (k + 1)
  rw [N_succ] at h3 ⊢
  omega

/-- The constructed sequence: `m n = n + o (block n)`. -/
def m (n : ℕ) : ℕ := n + o f (block n)

lemma m_eq (n : ℕ) : m f n = s f (block n) + (n - N (block n)) := by
  unfold m o
  have h1 := N_block_le n
  have h2 := N_le_s f (block n)
  omega

lemma strictMono_m : StrictMono (m f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold m
  have h : o f (block n) ≤ o f (block (n + 1)) :=
    o_mono f (block_mono (Nat.le_succ n))
  omega

lemma f_le_m (n : ℕ) : f n ≤ m f n := by
  have h1 : f n ≤ F f (block n) := le_F f (lt_N_block_succ n)
  have h2 : F f (block n) ≤ s f (block n) := F_le_s f _
  rw [m_eq]
  omega

lemma m_run (k j : ℕ) (hj : j ≤ k) : m f (N k + j) = s f k + j := by
  have hb : block (N k + j) = k := by
    apply block_eq (Nat.le_add_right _ _)
    rw [N_succ]
    omega
  rw [m_eq, hb, Nat.add_sub_cancel_left]

end Construction

section Density

lemma coe_mul_nat (ξ : ℝ) (n : ℕ) :
    ((ξ * n : ℝ) : AddCircle (1 : ℝ)) = n • (ξ : AddCircle (1 : ℝ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, AddCircle.coe_add, ih, succ_nsmul]

lemma exists_finite_dense {x : AddCircle (1 : ℝ)}
    (hx : DenseRange (fun n : ℕ => n • x)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ y, ∃ j : ℕ, j < L ∧ dist (j • x) y < ε := by
  have hcover : Set.univ ⊆ ⋃ n : ℕ, Metric.ball (n • x) ε := by
    intro y _
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hx y ε hε
    exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr hn⟩
  obtain ⟨t, ht⟩ := (isCompact_univ (X := AddCircle (1 : ℝ))).elim_finite_subcover (fun n : ℕ => Metric.ball (n • x) ε)
    (fun n : ℕ => Metric.isOpen_ball (x := n • x) (ε := ε)) hcover
  refine ⟨t.sup id + 1, fun y => ?_⟩
  obtain ⟨n, hn, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  exact ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn), by rw [dist_comm]; exact hy⟩

lemma dense_range_m (f : ℕ → ℕ) (ξ : ℝ) (hξ : Irrational ξ) :
    Dense (Set.range fun n => ((ξ * m f n : ℝ) : AddCircle (1 : ℝ))) := by
  rw [Metric.dense_iff]
  intro y ε hε
  have hz : DenseRange (fun z : ℤ => z • (ξ : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa using hξ
  have hn : DenseRange (fun n : ℕ => n • (ξ : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp hz
  obtain ⟨L, hL⟩ := exists_finite_dense hn ε hε
  obtain ⟨j, hjL, hj⟩ := hL (y - (s f L) • (ξ : AddCircle (1 : ℝ)))
  refine ⟨((ξ * m f (N L + j) : ℝ) : AddCircle (1 : ℝ)), ?_, ⟨N L + j, rfl⟩⟩
  rw [Metric.mem_ball, coe_mul_nat, m_run f L j (le_of_lt hjL), add_nsmul]
  have hy : y = (s f L) • (ξ : AddCircle (1 : ℝ)) +
      (y - (s f L) • (ξ : AddCircle (1 : ℝ))) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hy]
  rw [dist_add_left]
  exact hj

end Density

theorem exists_dense_of_growth (f : ℕ → ℕ) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, f n ≤ m n) ∧
      ∀ ξ : ℝ, Irrational ξ →
        Dense (Set.range fun n => (↑(ξ * m n) : AddCircle (1 : ℝ))) :=
  ⟨m f, strictMono_m f, f_le_m f, fun ξ hξ => dense_range_m f ξ hξ⟩

end Bugeaud06Batch4


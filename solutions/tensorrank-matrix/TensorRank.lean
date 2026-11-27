import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Instances.Complex
import Mathlib.Data.Holor
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open scoped Matrix

namespace TensorRankMatrix

noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

/-- The index `[i, j]` of a 2-holor. -/
def idx {m n : ℕ} (i : Fin m) (j : Fin n) : HolorIndex [m, n] :=
  ⟨[i.1, j.1], List.Forall₂.cons i.2 (List.Forall₂.cons j.2 List.Forall₂.nil)⟩

/-- The index `[i]` of a 1-holor. -/
def oneIdx {m : ℕ} (i : Fin m) : HolorIndex [m] :=
  ⟨[i.1], List.Forall₂.cons i.2 List.Forall₂.nil⟩

/-- Extract the unique coordinate of a 1-holor index. -/
def finOfOne {m : ℕ} (t : HolorIndex [m]) : Fin m :=
  ⟨t.1.get ⟨0, by have h := t.2.length_eq; simp at h; omega⟩, by
    have h := t.2.get (i := 0) (by have hlen := t.2.length_eq; simp at hlen; omega)
      (by simp)
    simpa using h⟩

@[simp] theorem finOfOne_oneIdx {m : ℕ} (i : Fin m) : finOfOne (oneIdx i) = i := by
  apply Fin.ext
  simp [finOfOne, oneIdx]

/-- The matrix of entries of a 2-holor. -/
def matrixOf {m n : ℕ} (T : Holor ℂ [m, n]) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => T (idx i j)

/-- The 2-holor of entries of a matrix. -/
def holorOf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Holor ℂ [m, n] :=
  fun t => A ⟨t.1.get ⟨0, by have h := t.2.length_eq; simp at h; omega⟩, by
      have h := t.2.get (i := 0) (by have hlen := t.2.length_eq; simp at hlen; omega)
        (by simp)
      simpa using h⟩
    ⟨t.1.get ⟨1, by have h := t.2.length_eq; simp at h; omega⟩, by
      have h := t.2.get (i := 1) (by have hlen := t.2.length_eq; simp at hlen; omega)
        (by simp)
      simpa using h⟩

theorem exists_idx {m n : ℕ} (t : HolorIndex [m, n]) :
    ∃ i j, t = idx i j := by
  obtain ⟨l, hl⟩ := t
  have hlen : l.length = 2 := by simpa using hl.length_eq
  match l, hl with
  | [a, b], h =>
    have ha : a < m := (List.forall₂_cons.mp h).1
    have hb : b < n := (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).1
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext rfl⟩
  | [], h => simp at hlen
  | [_], h => simp at hlen
  | _ :: _ :: _ :: _, h => simp at hlen

@[simp] theorem holorOf_idx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : holorOf A (idx i j) = A i j := by
  simp [holorOf, idx]

@[simp] theorem matrixOf_holorOf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matrixOf (holorOf A) = A := by
  ext i j
  simp [matrixOf]

@[simp] theorem holorOf_matrixOf {m n : ℕ} (T : Holor ℂ [m, n]) :
    holorOf (matrixOf T) = T := by
  funext t
  obtain ⟨i, j, rfl⟩ := exists_idx t
  simp [matrixOf]

@[simp] theorem matrixOf_zero {m n : ℕ} :
    matrixOf (0 : Holor ℂ [m, n]) = 0 := by
  ext i j
  rfl

@[simp] theorem matrixOf_add {m n : ℕ} (S T : Holor ℂ [m, n]) :
    matrixOf (S + T) = matrixOf S + matrixOf T := by
  ext i j
  rfl

/-- A 1-holor from a vector. -/
def holorOfVec {m : ℕ} (v : Fin m → ℂ) : Holor ℂ [m] :=
  fun t => v (finOfOne t)

@[simp] theorem holorOfVec_oneIdx {m : ℕ} (v : Fin m → ℂ) (i : Fin m) :
    holorOfVec v (oneIdx i) = v i := by
  simp [holorOfVec]

theorem mul_idx {m n : ℕ} (u : Holor ℂ [m]) (v : Holor ℂ [n])
    (i : Fin m) (j : Fin n) :
    Holor.mul u v (idx i j) = u (oneIdx i) * v (oneIdx j) := by
  simp [Holor.mul, HolorIndex.take, HolorIndex.drop, idx, oneIdx]

theorem matrixOf_mul {m n : ℕ} (u : Holor ℂ [m]) (v : Holor ℂ [n]) :
    matrixOf (Holor.mul u v) =
      Matrix.vecMulVec (fun i => u (oneIdx i)) (fun j => v (oneIdx j)) := by
  ext i j
  simp [matrixOf, mul_idx, Matrix.vecMulVec]

lemma rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (A + B).col j = A.col j + B.col j := by
    ext i
    simp [Matrix.col_apply]
  rw [hcol]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨j, rfl⟩)
    (Submodule.subset_span ⟨j, rfl⟩)

lemma exists_oneIdx {m : ℕ} (t : HolorIndex [m]) : ∃ i, t = oneIdx i := by
  obtain ⟨l, hl⟩ := t
  have hlen : l.length = 1 := by simpa using hl.length_eq
  match l, hl with
  | [a], h =>
    exact ⟨⟨a, (List.forall₂_cons.mp h).1⟩, Subtype.ext rfl⟩
  | [], h => simp at hlen
  | _ :: _ :: _, h => simp at hlen

lemma cprankMax1_vec {n : ℕ} (v : Fin n → ℂ) :
    Holor.CPRankMax1 (holorOfVec v) := by
  have hmul : Holor.mul (holorOfVec v) (fun _ => (1 : ℂ)) = holorOfVec v := by
    funext t
    obtain ⟨j, rfl⟩ := exists_oneIdx t
    simp [Holor.mul, HolorIndex.take, oneIdx]
  rw [← hmul]
  exact Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _)

lemma holor_sum_apply {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Holor ℂ [m, n])
    (t : HolorIndex [m, n]) : (∑ k ∈ s, f k) t = ∑ k ∈ s, f k t := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    show f a t + (∑ k ∈ s, f k) t = f a t + ∑ k ∈ s, f k t
    rw [ih]

lemma rank_matrixOf_le_one {m n : ℕ} {T : Holor ℂ [m, n]}
    (h : Holor.CPRankMax1 T) : (matrixOf T).rank ≤ 1 := by
  cases h with
  | cons u v _ =>
    rw [matrixOf_mul]
    exact Matrix.rank_vecMulVec_le _ _

lemma rank_matrixOf_le {m n k : ℕ} {T : Holor ℂ [m, n]}
    (h : Holor.CPRankMax k T) : (matrixOf T).rank ≤ k := by
  induction k generalizing T with
  | zero =>
    cases h with
    | zero => simp
  | succ k ih =>
    cases h with
    | succ n x y hx hy =>
      calc (matrixOf (x + y)).rank = (matrixOf x + matrixOf y).rank := by
            rw [matrixOf_add]
        _ ≤ (matrixOf x).rank + (matrixOf y).rank := rank_add_le _ _
        _ ≤ 1 + k := add_le_add (rank_matrixOf_le_one hx) (ih hy)
        _ = k + 1 := by omega

lemma cprankMax_rank {m n : ℕ} (T : Holor ℂ [m, n]) :
    Holor.CPRankMax (matrixOf T).rank T := by
  classical
  set A := matrixOf T with hAdef
  set r := A.rank with hrdef
  let b := Module.finBasisOfFinrankEq ℂ (Submodule.span ℂ (Set.range A.col))
    (by rw [← Matrix.rank_eq_finrank_span_cols])
  let B : Matrix (Fin m) (Fin r) ℂ := fun i k => (b k : Fin m → ℂ) i
  let C : Matrix (Fin r) (Fin n) ℂ :=
    fun k j => b.repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ k
  have hA : A = B * C := by
    ext i j
    have hsum := b.sum_repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hentry := congrArg (fun x : Submodule.span ℂ (Set.range A.col) =>
      (x : Fin m → ℂ) i) hsum
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hentry
    rw [Matrix.mul_apply]
    calc A i j = A.col j i := (Matrix.col_apply A j i).symm
      _ = ∑ k, B i k * C k j := by
          rw [← hentry]
          apply Finset.sum_congr rfl
          intro k _
          simp [B, C, mul_comm]
  let S : Holor ℂ [m, n] :=
    ∑ k, Holor.mul (holorOfVec fun i => B i k) (holorOfVec fun j => C k j)
  have hS : S = T := by
    funext t
    obtain ⟨i, j, rfl⟩ := exists_idx t
    have hentry : S (idx i j) = ∑ k, B i k * C k j := by
      show (∑ k, Holor.mul (holorOfVec fun i => B i k)
        (holorOfVec fun j => C k j)) (idx i j) = _
      rw [holor_sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_idx]
    rw [hentry]
    have : (∑ k, B i k * C k j) = A i j := by
      rw [hA]
      simp [Matrix.mul_apply]
    rw [this]
    rfl
  have hmax : Holor.CPRankMax r S := by
    have h := Holor.cprankMax_sum (Finset.univ)
      (fun k => Holor.mul (holorOfVec fun i => B i k) (holorOfVec fun j => C k j))
      (fun k _ => Holor.cprankMax_1 (Holor.CPRankMax1.cons _ _ (cprankMax1_vec _)))
    simpa [S] using h
  rwa [hS] at hmax

theorem cprank_eq_rank {m n : ℕ} (T : Holor ℂ [m, n]) :
    T.cprank = (matrixOf T).rank := by
  classical
  apply le_antisymm
  · unfold Holor.cprank
    exact Nat.find_min' _ (cprankMax_rank T)
  · have hspec := Nat.find_spec (p := fun n => Holor.CPRankMax n T)
      (H := ⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩)
    have hfind : Holor.cprank T = Nat.find (p := fun n => Holor.CPRankMax n T)
        ⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩ := rfl
    rw [hfind]
    exact rank_matrixOf_le hspec

/-- Embedding of `Fin (min m n)` into `Fin m`. -/
def embM {m n : ℕ} : Fin (min m n) → Fin m :=
  Fin.castLE (Nat.min_le_left m n)

/-- Embedding of `Fin (min m n)` into `Fin n`. -/
def embN {m n : ℕ} : Fin (min m n) → Fin n :=
  Fin.castLE (Nat.min_le_right m n)

/-- The determinant of the top-left maximal minor. -/
def minorDet {m n : ℕ} (T : Holor ℂ [m, n]) : ℂ :=
  ((matrixOf T).submatrix embM embN).det

lemma continuous_matrixOf {m n : ℕ} :
    Continuous (matrixOf (m := m) (n := n)) := by
  apply continuous_matrix
  intro i j
  exact continuous_apply (idx i j)

lemma continuous_minorDet {m n : ℕ} : Continuous (minorDet (m := m) (n := n)) :=
  (continuous_matrixOf.matrix_submatrix embM embN).matrix_det

lemma isOpen_minorDet_ne_zero {m n : ℕ} :
    IsOpen {T : Holor ℂ [m, n] | minorDet T ≠ 0} := by
  have h : {T : Holor ℂ [m, n] | minorDet T ≠ 0} =
      minorDet ⁻¹' {0}ᶜ := by
    ext T
    simp
  rw [h]
  exact isOpen_compl_singleton.preimage continuous_minorDet

/-- The perturbation matrix: identity on the top-left maximal minor. -/
def pertMat {m n : ℕ} : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.1 < min m n then 1 else 0

/-- The perturbation holor. -/
def pertHolor {m n : ℕ} : Holor ℂ [m, n] := holorOf pertMat

lemma matrixOf_add_smul_pert {m n : ℕ} (T : Holor ℂ [m, n]) (t : ℂ) :
    matrixOf (T + t • pertHolor) = matrixOf T + t • pertMat := by
  ext i j
  simp only [matrixOf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  show T (idx i j) + t * pertHolor (idx i j) = T (idx i j) + t * pertMat i j
  simp [pertHolor]

lemma submatrix_pertMat {m n : ℕ} :
    (pertMat (m := m) (n := n)).submatrix (embM (m := m) (n := n))
      (embN (m := m) (n := n)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.submatrix_apply, pertMat, Matrix.of_apply, embM, embN,
      Fin.val_castLE, Matrix.one_apply]
    simp [i.isLt]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [Matrix.submatrix_apply, pertMat, embM, embN, hij, hne]

lemma minorDet_add_smul_pert {m n : ℕ} (T : Holor ℂ [m, n]) (t : ℂ) :
    minorDet (T + t • pertHolor) =
      Polynomial.eval t
        (-((matrixOf T).submatrix (embM (m := m) (n := n))
          (embN (m := m) (n := n)))).charpoly := by
  have hmat : ((matrixOf T + t • pertMat).submatrix (embM (m := m) (n := n))
        (embN (m := m) (n := n))) =
      (matrixOf T).submatrix (embM (m := m) (n := n)) (embN (m := m) (n := n)) +
        t • 1 := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, pertMat, embM, embN, Fin.ext_iff, smul_eq_mul]
    split_ifs <;> first
      | rfl
      | (exfalso; have hi := i.isLt; have hj := j.isLt; omega)
  rw [Matrix.eval_charpoly, minorDet, matrixOf_add_smul_pert, hmat]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_eq_add_neg]
  split_ifs <;> first | rfl | ring

lemma exists_small_not_root {p : Polynomial ℂ} (hp : p ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℂ, t ∈ Metric.ball 0 δ ∧ ¬p.IsRoot t := by
  classical
  set S := (Polynomial.finite_setOfPred_isRoot hp).toFinset with hS
  by_contra hcon
  push Not at hcon
  have hball : ∀ k : ℕ, ((δ / ((k : ℝ) + 2) : ℝ) : ℂ) ∈ Metric.ball 0 δ := by
    intro k
    rw [Metric.mem_ball, dist_zero_right]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact div_lt_self hδ (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hsub : (Finset.range (S.card + 1)).image
      (fun k : ℕ => ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) ⊆ S := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hS, Set.Finite.mem_toFinset]
    exact hcon _ (hball k)
  have hinj : Set.InjOn (fun k : ℕ => ((δ / ((k : ℝ) + 2) : ℝ) : ℂ))
      (Finset.range (S.card + 1)) := by
    intro a _ b _ hab
    have hreal : δ / ((a : ℝ) + 2) = δ / ((b : ℝ) + 2) := by
      exact_mod_cast Complex.ofReal_inj.mp hab
    have hposa : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hposb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hposa.ne' hposb.ne'] at hreal
    have : (a : ℝ) = b := by
      have h3 := mul_left_cancel₀ hδ.ne' hreal
      linarith
    exact_mod_cast this
  have hcard : ((Finset.range (S.card + 1)).image
      (fun k : ℕ => ((δ / ((k : ℝ) + 2) : ℝ) : ℂ))).card = S.card + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have := Finset.card_le_card hsub
  omega

lemma dense_minorDet_ne_zero {m n : ℕ} :
    Dense {T : Holor ℂ [m, n] | minorDet T ≠ 0} := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  obtain ⟨T, hTV⟩ := hVne
  have hcont : Continuous fun t : ℂ => T + t • pertHolor (m := m) (n := n) := by
    apply continuous_pi
    intro tIdx
    have hfun : (fun t : ℂ => (T + t • pertHolor (m := m) (n := n)) tIdx) =
        fun t => T tIdx + t * pertHolor tIdx := rfl
    rw [hfun]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hmem : (fun t : ℂ => T + t • pertHolor (m := m) (n := n)) ⁻¹' V ∈
      nhds 0 :=
    hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa using hTV))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set p := (-((matrixOf T).submatrix (embM (m := m) (n := n))
    (embN (m := m) (n := n)))).charpoly with hpdef
  have hp : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  obtain ⟨t, htball, htroot⟩ := exists_small_not_root hp hδ
  refine ⟨T + t • pertHolor, hball htball, ?_⟩
  show minorDet (T + t • pertHolor (m := m) (n := n)) ≠ 0
  rw [minorDet_add_smul_pert]
  exact fun h => htroot h

theorem isGenericRank_matrix (m n : ℕ) :
    IsGenericRank [m, n] (min m n) := by
  refine ⟨{T | minorDet T ≠ 0}, isOpen_minorDet_ne_zero,
    dense_minorDet_ne_zero, ?_⟩
  intro T hT
  rw [cprank_eq_rank]
  apply le_antisymm
  · exact le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)
  · have hsub : ((matrixOf T).submatrix (embM (m := m) (n := n))
        (embN (m := m) (n := n))).rank = min m n := by
      rw [Matrix.rank_of_det_ne_zero hT]
      simp
    exact hsub ▸ Matrix.rank_submatrix_le _ _ _

end TensorRankMatrix

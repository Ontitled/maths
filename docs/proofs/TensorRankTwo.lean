import Mathlib.Data.Complex.Basic
import Mathlib.Data.Holor
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

open scoped Matrix

namespace TensorRankTwo

/-- Maximal rank, copied from the upstream statement file. -/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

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


/-- The index `[k, i, j]` of a 3-holor with first dimension `2`. -/
def idx3 {m n : ℕ} (k : Fin 2) (i : Fin m) (j : Fin n) :
    HolorIndex [2, m, n] :=
  ⟨[k.1, i.1, j.1], List.Forall₂.cons k.2
    (List.Forall₂.cons i.2 (List.Forall₂.cons j.2 List.Forall₂.nil))⟩

theorem exists_idx3 {m n : ℕ} (t : HolorIndex [2, m, n]) :
    ∃ k i j, t = idx3 k i j := by
  obtain ⟨l, hl⟩ := t
  have hlen : l.length = 3 := by simpa using hl.length_eq
  match l, hl with
  | [a, b, c], h =>
    have ha : a < 2 := (List.forall₂_cons.mp h).1
    have hb : b < m := (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).1
    have hc : c < n :=
      (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).2).1
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, Subtype.ext rfl⟩
  | [], h => simp at hlen
  | [_], h => simp at hlen
  | [_, _], h => simp at hlen
  | _ :: _ :: _ :: _ :: _, h => simp at hlen

/-- The `k`-th matrix slice of a two-slice tensor. -/
def sliceMatrix {m n : ℕ} (T : Holor ℂ [2, m, n]) (k : Fin 2) :
    Matrix (Fin m) (Fin n) ℂ :=
  matrixOf (Holor.slice T k.1 k.2)

theorem sliceMatrix_apply {m n : ℕ} (T : Holor ℂ [2, m, n]) (k : Fin 2)
    (i : Fin m) (j : Fin n) :
    sliceMatrix T k i j = T (idx3 k i j) := by
  simp [sliceMatrix, matrixOf, Holor.slice, idx3, idx]

/-- Assemble a two-slice tensor from its two matrix slices. -/
def ofSlices {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    Holor ℂ [2, m, n] :=
  Holor.mul (Holor.unitVec 2 0) (holorOf A) + Holor.mul (Holor.unitVec 2 1) (holorOf B)

theorem slice_ofSlices_zero {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    sliceMatrix (ofSlices A B) 0 = A := by
  unfold sliceMatrix ofSlices
  rw [← Holor.slice_add, Holor.slice_unitVec_mul, Holor.slice_unitVec_mul]
  simp

theorem slice_ofSlices_one {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    sliceMatrix (ofSlices A B) 1 = B := by
  unfold sliceMatrix ofSlices
  rw [← Holor.slice_add, Holor.slice_unitVec_mul, Holor.slice_unitVec_mul]
  simp

theorem ofSlices_sliceMatrix {m n : ℕ} (T : Holor ℂ [2, m, n]) :
    ofSlices (sliceMatrix T 0) (sliceMatrix T 1) = T := by
  apply Holor.slice_eq
  funext i hi
  interval_cases i
  · have h0 : Holor.slice (ofSlices (sliceMatrix T 0) (sliceMatrix T 1)) 0 hi =
        holorOf (sliceMatrix T 0) := by
      have := congrArg holorOf (slice_ofSlices_zero (sliceMatrix T 0) (sliceMatrix T 1))
      simpa [sliceMatrix] using this
    rw [h0]
    simp [sliceMatrix]
  · have h1 : Holor.slice (ofSlices (sliceMatrix T 0) (sliceMatrix T 1)) 1 hi =
        holorOf (sliceMatrix T 1) := by
      have := congrArg holorOf (slice_ofSlices_one (sliceMatrix T 0) (sliceMatrix T 1))
      simpa [sliceMatrix] using this
    rw [h1]
    simp [sliceMatrix]

theorem ofSlices_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (k : Fin 2) (i : Fin m) (j : Fin n) :
    ofSlices A B (idx3 k i j) = if k = 0 then A i j else B i j := by
  have hk : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · simp [← sliceMatrix_apply, slice_ofSlices_zero]
  · simp [← sliceMatrix_apply, slice_ofSlices_one]

lemma cprankMax_cprank {ds : List ℕ} (T : Holor ℂ ds) :
    Holor.CPRankMax T.cprank T := by
  classical
  unfold Holor.cprank
  exact Nat.find_spec (p := fun n => Holor.CPRankMax n T)
    (H := ⟨ds.prod, Holor.cprankMax_upper_bound T⟩)

lemma cprank_le_of_cprankMax {ds : List ℕ} {T : Holor ℂ ds} {r : ℕ}
    (h : Holor.CPRankMax r T) : T.cprank ≤ r := by
  classical
  unfold Holor.cprank
  exact Nat.find_min' (p := fun n => Holor.CPRankMax n T)
    ⟨ds.prod, Holor.cprankMax_upper_bound T⟩ h

lemma cprankMax_slice_embed {m n : ℕ} (k : Fin 2) (S : Holor ℂ [m, n]) :
    Holor.CPRankMax S.cprank (Holor.mul (Holor.unitVec 2 k.1) S) :=
  Holor.cprankMax_mul _ _ _ (cprankMax_cprank S)

theorem cprank_le_rank_add_rank {m n : ℕ} (T : Holor ℂ [2, m, n]) :
    T.cprank ≤ (sliceMatrix T 0).rank + (sliceMatrix T 1).rank := by
  have hT : T = Holor.mul (Holor.unitVec 2 0) (Holor.slice T 0 (by norm_num)) +
      Holor.mul (Holor.unitVec 2 1) (Holor.slice T 1 (by norm_num)) := by
    conv_lhs => rw [← ofSlices_sliceMatrix T]
    simp only [ofSlices, sliceMatrix, holorOf_matrixOf, Fin.val_zero, Fin.val_one]
  have hmax : Holor.CPRankMax
      ((sliceMatrix T 0).rank + (sliceMatrix T 1).rank) T := by
    have h0 := cprankMax_slice_embed (0 : Fin 2) (Holor.slice T 0 (by norm_num))
    have h1 := cprankMax_slice_embed (1 : Fin 2) (Holor.slice T 1 (by norm_num))
    rw [cprank_eq_rank] at h0 h1
    have hsum := Holor.cprankMax_add h0 h1
    simpa only [sliceMatrix, Fin.val_zero, Fin.val_one, ← hT] using hsum
  exact cprank_le_of_cprankMax hmax


theorem mul_idx3 {m n : ℕ} (a : Holor ℂ [2]) (z : Holor ℂ [m, n])
    (k : Fin 2) (i : Fin m) (j : Fin n) :
    Holor.mul a z (idx3 k i j) = a (oneIdx k) * z (idx i j) := by
  simp [Holor.mul, HolorIndex.take, HolorIndex.drop, idx3, idx, oneIdx]

/-- A rank-one two-slice term with slice coefficients `α, β` and matrix `R`. -/
def term {m n : ℕ} (α β : ℂ) (R : Matrix (Fin m) (Fin n) ℂ) :
    Holor ℂ [2, m, n] :=
  Holor.mul (holorOfVec ![α, β]) (holorOf R)

theorem term_apply {m n : ℕ} (α β : ℂ) (R : Matrix (Fin m) (Fin n) ℂ)
    (k : Fin 2) (i : Fin m) (j : Fin n) :
    term α β R (idx3 k i j) = (if k = 0 then α else β) * R i j := by
  have hk : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · simp [term, mul_idx3]
  · simp [term, mul_idx3]

theorem ofSlices_add {m n : ℕ} (A B A' B' : Matrix (Fin m) (Fin n) ℂ) :
    ofSlices (A + A') (B + B') = ofSlices A B + ofSlices A' B' := by
  funext t
  obtain ⟨k, i, j, rfl⟩ := exists_idx3 t
  show ofSlices (A + A') (B + B') (idx3 k i j) =
    ofSlices A B (idx3 k i j) + ofSlices A' B' (idx3 k i j)
  rw [ofSlices_apply, ofSlices_apply, ofSlices_apply]
  split_ifs <;> simp [Matrix.add_apply]

theorem ofSlices_zero {m n : ℕ} :
    ofSlices (0 : Matrix (Fin m) (Fin n) ℂ) 0 = 0 := by
  funext t
  obtain ⟨k, i, j, rfl⟩ := exists_idx3 t
  show ofSlices (0 : Matrix (Fin m) (Fin n) ℂ) 0 (idx3 k i j) = 0
  simp [ofSlices_apply, Matrix.zero_apply]

lemma eq_zero_of_cprankMax_zero {ds : List ℕ} {T : Holor ℂ ds}
    (h : Holor.CPRankMax 0 T) : T = 0 := by
  cases h
  rfl

lemma cprankMax1_zero {ds : List ℕ} : Holor.CPRankMax1 (0 : Holor ℂ ds) := by
  induction ds with
  | nil => exact Holor.CPRankMax1.nil _
  | cons d ds ih =>
    have h0 : (0 : Holor ℂ (d :: ds)) = Holor.mul (0 : Holor ℂ [d]) (0 : Holor ℂ ds) :=
      (Holor.zero_mul (ds₁ := [d]) (0 : Holor ℂ ds)).symm
    rw [h0]
    exact Holor.CPRankMax1.cons _ _ ih

lemma cprankMax_mono {ds : List ℕ} {T : Holor ℂ ds} {r s : ℕ}
    (h : Holor.CPRankMax r T) (hrs : r ≤ s) : Holor.CPRankMax s T := by
  induction hrs with
  | refl => exact h
  | step _ ih =>
    have := Holor.CPRankMax.succ _ 0 T cprankMax1_zero ih
    simpa using this

lemma cprankMax1_of_cprankMax_one {ds : List ℕ} {T : Holor ℂ ds}
    (h : Holor.CPRankMax 1 T) : Holor.CPRankMax1 T := by
  cases h with
  | succ n x y hx hy =>
    cases hy
    simpa using hx

lemma cprankMax1_holorOf_of_rank_le_one {m n : ℕ}
    {R : Matrix (Fin m) (Fin n) ℂ} (hR : R.rank ≤ 1) :
    Holor.CPRankMax1 (holorOf R) := by
  have hmax := cprankMax_rank (holorOf R)
  rw [matrixOf_holorOf] at hmax
  interval_cases hr : R.rank
  · have h0 : holorOf R = 0 := eq_zero_of_cprankMax_zero hmax
    rw [h0]
    exact cprankMax1_zero
  · exact cprankMax1_of_cprankMax_one hmax

lemma cprankMax1_term {m n : ℕ} {α β : ℂ} {R : Matrix (Fin m) (Fin n) ℂ}
    (hR : R.rank ≤ 1) : Holor.CPRankMax1 (term α β R) := by
  unfold term
  exact Holor.CPRankMax1.cons _ _ (cprankMax1_holorOf_of_rank_le_one hR)

/-- A decomposition of the slice pair `(A, B)` into at most `r` rank-one terms. -/
def HasDecomp {m n : ℕ} (r : ℕ) (A B : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ l : List (ℂ × ℂ × Matrix (Fin m) (Fin n) ℂ),
    l.length ≤ r ∧
    (∀ p ∈ l, p.2.2.rank ≤ 1) ∧
    A = (l.map fun p => p.1 • p.2.2).sum ∧
    B = (l.map fun p => p.2.1 • p.2.2).sum

theorem cprankMax_ofSlices_of_hasDecomp {m n r : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℂ} (h : HasDecomp r A B) :
    Holor.CPRankMax r (ofSlices A B) := by
  obtain ⟨l, hlen, hR, hA, hB⟩ := h
  have key : ∀ l : List (ℂ × ℂ × Matrix (Fin m) (Fin n) ℂ),
      (∀ p ∈ l, p.2.2.rank ≤ 1) →
      Holor.CPRankMax l.length
        (ofSlices (l.map fun p => p.1 • p.2.2).sum
          (l.map fun p => p.2.1 • p.2.2).sum) := by
    intro l
    induction l with
    | nil => intro _; simp [ofSlices_zero, Holor.CPRankMax.zero]
    | cons p l ih =>
      intro hR
      have hp : p.2.2.rank ≤ 1 := hR p (by simp)
      have hl : ∀ q ∈ l, q.2.2.rank ≤ 1 := fun q hq => hR q (List.mem_cons_of_mem _ hq)
      have hterm : ofSlices (p.1 • p.2.2) (p.2.1 • p.2.2) = term p.1 p.2.1 p.2.2 := by
        funext t
        obtain ⟨k, i, j, rfl⟩ := exists_idx3 t
        simp [ofSlices_apply, term_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum : ofSlices ((p :: l).map fun p => p.1 • p.2.2).sum
            ((p :: l).map fun p => p.2.1 • p.2.2).sum =
          term p.1 p.2.1 p.2.2 +
            ofSlices (l.map fun p => p.1 • p.2.2).sum
              (l.map fun p => p.2.1 • p.2.2).sum := by
        simp only [List.map_cons, List.sum_cons]
        rw [ofSlices_add, hterm]
      rw [hsum]
      have h1 : Holor.CPRankMax 1 (term p.1 p.2.1 p.2.2) :=
        Holor.cprankMax_1 (cprankMax1_term hp)
      have := Holor.cprankMax_add h1 (ih hl)
      simpa [Nat.add_comm] using this
  have hmax := key l hR
  rw [← hA, ← hB] at hmax
  exact cprankMax_mono hmax hlen

theorem sliceMatrix_add {m n : ℕ} (S T : Holor ℂ [2, m, n]) (k : Fin 2) :
    sliceMatrix (S + T) k = sliceMatrix S k + sliceMatrix T k := by
  ext i j
  rw [Matrix.add_apply, sliceMatrix_apply, sliceMatrix_apply, sliceMatrix_apply]
  rfl

theorem hasDecomp_of_cprankMax {m n r : ℕ} {T : Holor ℂ [2, m, n]}
    (h : Holor.CPRankMax r T) :
    HasDecomp r (sliceMatrix T 0) (sliceMatrix T 1) := by
  induction r generalizing T with
  | zero =>
    have hT : T = 0 := eq_zero_of_cprankMax_zero h
    refine ⟨[], by simp, by simp, ?_, ?_⟩ <;> simp [hT, sliceMatrix, Holor.slice_zero]
  | succ r ih =>
    cases h with
    | succ n x y hx hy =>
      obtain ⟨l, hlen, hR, hA, hB⟩ := ih hy
      cases hx with
      | cons a z hz =>
        refine ⟨(a (oneIdx 0), a (oneIdx 1), matrixOf z) :: l, by simpa using hlen,
          ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact rank_matrixOf_le_one hz
          · exact hR p hp
        · have hx0 : sliceMatrix (Holor.mul a z) 0 = a (oneIdx 0) • matrixOf z := by
            ext i j
            simp [sliceMatrix_apply, mul_idx3, matrixOf, Matrix.smul_apply, smul_eq_mul]
          rw [sliceMatrix_add, hx0, hA]
          simp
        · have hx1 : sliceMatrix (Holor.mul a z) 1 = a (oneIdx 1) • matrixOf z := by
            ext i j
            simp [sliceMatrix_apply, mul_idx3, matrixOf, Matrix.smul_apply, smul_eq_mul]
          rw [sliceMatrix_add, hx1, hB]
          simp


theorem HasDecomp.mode1 {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (G : Matrix (Fin 2) (Fin 2) ℂ) (h : HasDecomp r A B) :
    HasDecomp r (G 0 0 • A + G 0 1 • B) (G 1 0 • A + G 1 1 • B) := by
  obtain ⟨l, hlen, hR, hA, hB⟩ := h
  refine ⟨l.map fun p => (G 0 0 * p.1 + G 0 1 * p.2.1,
    G 1 0 * p.1 + G 1 1 * p.2.1, p.2.2), by simpa using hlen, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hR q hq
  · rw [hA, hB]
    clear hlen hR hA hB
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      module
  · rw [hA, hB]
    clear hlen hR hA hB
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      module

theorem HasDecomp.mode2 {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (P : Matrix (Fin m) (Fin m) ℂ) (h : HasDecomp r A B) :
    HasDecomp r (P * A) (P * B) := by
  obtain ⟨l, hlen, hR, hA, hB⟩ := h
  refine ⟨l.map fun p => (p.1, p.2.1, P * p.2.2), by simpa using hlen, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (Matrix.rank_mul_le_right P q.2.2).trans (hR q hq)
  · rw [hA]
    clear hlen hR hA hB
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [Matrix.mul_add, ← ih]
      simp
  · rw [hB]
    clear hlen hR hA hB
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [Matrix.mul_add, ← ih]
      simp

theorem HasDecomp.mode3 {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (h : HasDecomp r A B) :
    HasDecomp r (A * Q) (B * Q) := by
  obtain ⟨l, hlen, hR, hA, hB⟩ := h
  refine ⟨l.map fun p => (p.1, p.2.1, p.2.2 * Q), by simpa using hlen, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (Matrix.rank_mul_le_left q.2.2 Q).trans (hR q hq)
  · rw [hA]
    clear hlen hR hA hB
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [Matrix.add_mul, ← ih]
      simp
  · rw [hB]
    clear hlen hR hA hB
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [Matrix.add_mul, ← ih]
      simp

/-- Mix the two slices by a `2 × 2` matrix (mode-1 action). -/
def mode1 {m n : ℕ} (G : Matrix (Fin 2) (Fin 2) ℂ) (T : Holor ℂ [2, m, n]) :
    Holor ℂ [2, m, n] :=
  ofSlices (G 0 0 • sliceMatrix T 0 + G 0 1 • sliceMatrix T 1)
    (G 1 0 • sliceMatrix T 0 + G 1 1 • sliceMatrix T 1)

/-- Left-multiply both slices by `P` (mode-2 action). -/
def mode2 {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (T : Holor ℂ [2, m, n]) :
    Holor ℂ [2, m, n] :=
  ofSlices (P * sliceMatrix T 0) (P * sliceMatrix T 1)

/-- Right-multiply both slices by `Q` (mode-3 action). -/
def mode3 {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (T : Holor ℂ [2, m, n]) :
    Holor ℂ [2, m, n] :=
  ofSlices (sliceMatrix T 0 * Q) (sliceMatrix T 1 * Q)

theorem cprank_mode1_le {m n : ℕ} (G : Matrix (Fin 2) (Fin 2) ℂ)
    (T : Holor ℂ [2, m, n]) : (mode1 G T).cprank ≤ T.cprank :=
  cprank_le_of_cprankMax
    (cprankMax_ofSlices_of_hasDecomp
      ((hasDecomp_of_cprankMax (cprankMax_cprank T)).mode1 G))

theorem cprank_mode2_le {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (T : Holor ℂ [2, m, n]) : (mode2 P T).cprank ≤ T.cprank :=
  cprank_le_of_cprankMax
    (cprankMax_ofSlices_of_hasDecomp
      ((hasDecomp_of_cprankMax (cprankMax_cprank T)).mode2 P))

theorem cprank_mode3_le {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (T : Holor ℂ [2, m, n]) : (mode3 Q T).cprank ≤ T.cprank :=
  cprank_le_of_cprankMax
    (cprankMax_ofSlices_of_hasDecomp
      ((hasDecomp_of_cprankMax (cprankMax_cprank T)).mode3 Q))

theorem mode1_one {m n : ℕ} (T : Holor ℂ [2, m, n]) : mode1 1 T = T := by
  unfold mode1
  simp [ofSlices_sliceMatrix]

theorem mode2_one {m n : ℕ} (T : Holor ℂ [2, m, n]) : mode2 1 T = T := by
  unfold mode2
  simp [ofSlices_sliceMatrix]

theorem mode3_one {m n : ℕ} (T : Holor ℂ [2, m, n]) : mode3 1 T = T := by
  unfold mode3
  simp [ofSlices_sliceMatrix]

theorem mode1_comp {m n : ℕ} (G G' : Matrix (Fin 2) (Fin 2) ℂ)
    (T : Holor ℂ [2, m, n]) : mode1 G' (mode1 G T) = mode1 (G' * G) T := by
  unfold mode1
  rw [slice_ofSlices_zero, slice_ofSlices_one]
  congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> module

theorem mode2_comp {m n : ℕ} (P P' : Matrix (Fin m) (Fin m) ℂ)
    (T : Holor ℂ [2, m, n]) : mode2 P' (mode2 P T) = mode2 (P' * P) T := by
  unfold mode2
  rw [slice_ofSlices_zero, slice_ofSlices_one, Matrix.mul_assoc, Matrix.mul_assoc]

theorem mode3_comp {m n : ℕ} (Q Q' : Matrix (Fin n) (Fin n) ℂ)
    (T : Holor ℂ [2, m, n]) : mode3 Q' (mode3 Q T) = mode3 (Q * Q') T := by
  unfold mode3
  rw [slice_ofSlices_zero, slice_ofSlices_one, Matrix.mul_assoc, Matrix.mul_assoc]

theorem cprank_mode1_eq {m n : ℕ} {G G' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : G' * G = 1) (T : Holor ℂ [2, m, n]) :
    (mode1 G T).cprank = T.cprank := by
  apply le_antisymm (cprank_mode1_le G T)
  have hle := cprank_mode1_le G' (mode1 G T)
  rw [mode1_comp, h, mode1_one] at hle
  exact hle

theorem cprank_mode2_eq {m n : ℕ} {P P' : Matrix (Fin m) (Fin m) ℂ}
    (h : P' * P = 1) (T : Holor ℂ [2, m, n]) :
    (mode2 P T).cprank = T.cprank := by
  apply le_antisymm (cprank_mode2_le P T)
  have hle := cprank_mode2_le P' (mode2 P T)
  rw [mode2_comp, h, mode2_one] at hle
  exact hle

theorem cprank_mode3_eq {m n : ℕ} {Q Q' : Matrix (Fin n) (Fin n) ℂ}
    (h : Q * Q' = 1) (T : Holor ℂ [2, m, n]) :
    (mode3 Q T).cprank = T.cprank := by
  apply le_antisymm (cprank_mode3_le Q T)
  have hle := cprank_mode3_le Q' (mode3 Q T)
  rw [mode3_comp, h, mode3_one] at hle
  exact hle


/-- Trivial two-slice bound: each slice has rank at most `min m n`. -/
theorem cprank_le_two_mul_min {m n : ℕ} (T : Holor ℂ [2, m, n]) :
    T.cprank ≤ 2 * min m n := by
  have h := cprank_le_rank_add_rank T
  have h0 : (sliceMatrix T 0).rank ≤ min m n :=
    le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)
  have h1 : (sliceMatrix T 1).rank ≤ min m n :=
    le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)
  omega

/-- A singular `2 × 2` complex matrix has rank at most one, by an explicit
outer-product decomposition. -/
theorem rank_le_one_of_det_eq_zero_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : M.det = 0) : M.rank ≤ 1 := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    rw [Matrix.det_fin_two] at h
    exact h
  by_cases ha : M 0 0 = 0
  · have hbc : M 0 1 * M 1 0 = 0 := by
      simpa [ha] using hdet
    rcases mul_eq_zero.mp hbc with hb | hc
    · have hM : M = Matrix.vecMulVec ![0, 1] ![M 1 0, M 1 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, ha, hb]
      rw [hM]
      exact Matrix.rank_vecMulVec_le _ _
    · have hM : M = Matrix.vecMulVec ![M 0 1, M 1 1] ![0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, ha, hc]
      rw [hM]
      exact Matrix.rank_vecMulVec_le _ _
  · have hM : M = Matrix.vecMulVec ![M 0 0, M 1 0] ![1, M 0 1 / M 0 0] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.vecMulVec]
      · have h01 : M 0 1 = M 0 0 * (M 0 1 / M 0 0) := by
          field_simp
        simpa [Matrix.vecMulVec] using h01
      · simp [Matrix.vecMulVec]
      · have h11 : M 1 1 = M 1 0 * (M 0 1 / M 0 0) := by
          rw [← mul_div_assoc, eq_div_iff ha]
          linear_combination hdet
        simpa [Matrix.vecMulVec] using h11
    rw [hM]
    exact Matrix.rank_vecMulVec_le _ _

/-- For a pencil `A - lam B` with `B` nonsingular, some `lam` makes `A - lam B`
singular: `det (A - lam B)` is a quadratic polynomial in `lam` with leading
coefficient `det B ≠ 0`, hence has a root over `ℂ`. -/
theorem exists_det_sub_smul_eq_zero_fin_two (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B.det ≠ 0) : ∃ lam : ℂ, (A - lam • B).det = 0 := by
  set p : Polynomial ℂ := Polynomial.C B.det * Polynomial.X ^ 2 +
    Polynomial.C (-(A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0)) *
      Polynomial.X + Polynomial.C A.det with hpdef
  have hdeg : p.degree ≠ 0 := by
    rw [hpdef, Polynomial.degree_quadratic hB]
    simp
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨lam, ?_⟩
  have heval : p.eval lam = 0 := hlam
  have hdet : (A - lam • B).det = B.det * lam ^ 2 -
      (A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0) * lam + A.det := by
    simp [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  simp only [hpdef, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] at heval
  linear_combination heval

theorem sliceMatrix_mode1_zero {m n : ℕ} (G : Matrix (Fin 2) (Fin 2) ℂ)
    (T : Holor ℂ [2, m, n]) :
    sliceMatrix (mode1 G T) 0 = G 0 0 • sliceMatrix T 0 + G 0 1 • sliceMatrix T 1 := by
  unfold mode1
  rw [slice_ofSlices_zero]

theorem sliceMatrix_mode1_one {m n : ℕ} (G : Matrix (Fin 2) (Fin 2) ℂ)
    (T : Holor ℂ [2, m, n]) :
    sliceMatrix (mode1 G T) 1 = G 1 0 • sliceMatrix T 0 + G 1 1 • sliceMatrix T 1 := by
  unfold mode1
  rw [slice_ofSlices_one]

/-- Upper bound for the smallest nontrivial two-slice format: every
`2 × 2 × 2` complex tensor has CP rank at most `3`. -/
theorem cprank_le_three_two_two_two (T : Holor ℂ [2, 2, 2]) : T.cprank ≤ 3 := by
  set A := sliceMatrix T 0 with hAdef
  set B := sliceMatrix T 1 with hBdef
  have hsum := cprank_le_rank_add_rank T
  rw [← hAdef, ← hBdef] at hsum
  have hA2 : A.rank ≤ 2 := Matrix.rank_le_width A
  have hB2 : B.rank ≤ 2 := Matrix.rank_le_width B
  by_cases hA1 : A.rank ≤ 1
  · omega
  by_cases hB1 : B.rank ≤ 1
  · omega
  have hBdet : B.det ≠ 0 := fun hd => hB1 (rank_le_one_of_det_eq_zero_fin_two B hd)
  obtain ⟨lam, hlam⟩ := exists_det_sub_smul_eq_zero_fin_two A B hBdet
  have hrank1 : (A - lam • B).rank ≤ 1 := rank_le_one_of_det_eq_zero_fin_two _ hlam
  set G : Matrix (Fin 2) (Fin 2) ℂ := !![1, -lam; 0, 1] with hG
  set G' : Matrix (Fin 2) (Fin 2) ℂ := !![1, lam; 0, 1] with hG'
  have hGG : G' * G = 1 := by
    rw [hG, hG']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hceq : (mode1 G T).cprank = T.cprank := cprank_mode1_eq hGG T
  have hle := cprank_le_rank_add_rank (mode1 G T)
  have hs0 : sliceMatrix (mode1 G T) 0 = A - lam • B := by
    rw [sliceMatrix_mode1_zero, hG]
    simp [sub_eq_add_neg, hAdef, hBdef]
  have hs1 : sliceMatrix (mode1 G T) 1 = B := by
    rw [sliceMatrix_mode1_one, hG]
    simp [hBdef]
  rw [hs0, hs1] at hle
  omega


lemma rank_smul_le_one {m n : ℕ} {c : ℂ} {R : Matrix (Fin m) (Fin n) ℂ}
    (hR : R.rank ≤ 1) : (c • R).rank ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors R (mem_nonZeroDivisors_of_ne_zero hc)]
    exact hR

/-- The slice pair of the W tensor admits no decomposition into two
rank-one terms: for every `lam`, `det (A - lam B) = -1`, while a two-term
decomposition would force some `A - lam B` to have rank at most one. -/
theorem not_hasDecomp_two_W :
    ¬ HasDecomp 2 !![0, 1; 1, 0] !![1, 0; 0, 0] := by
  rintro ⟨l, hlen, hR, hA, hB⟩
  rcases l with _ | ⟨p, l⟩
  · simp at hA
    have h01 := congrFun (congrFun hA 0) 1
    simp at h01
  rcases l with _ | ⟨q, l⟩
  · simp at hA
    have hrank : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).rank ≤ 1 := by
      rw [hA]
      exact rank_smul_le_one (hR p (by simp))
    have hrank2 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
      rw [Matrix.rank_of_det_ne_zero (by simp [Matrix.det_fin_two])]
      simp
    omega
  rcases l with _ | ⟨r, l⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hA hB
    have hpR : p.2.2.rank ≤ 1 := hR p (by simp)
    have hqR : q.2.2.rank ≤ 1 := hR q (by simp)
    have hdet : ∀ lam : ℂ,
        (!![0, 1; 1, 0] - lam • !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
      intro lam
      simp [Matrix.det_fin_two]
    have key : ∀ (lam : ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
        S.rank ≤ 1 →
        !![0, 1; 1, 0] - lam • !![1, 0; 0, 0] = c • S → False := by
      intro lam S c hS heq
      have hrank : (!![0, 1; 1, 0] - lam • !![1, 0; 0, 0] :
          Matrix (Fin 2) (Fin 2) ℂ).rank ≤ 1 := by
        rw [heq]
        exact rank_smul_le_one hS
      have hdet0 : (!![0, 1; 1, 0] - lam • !![1, 0; 0, 0] :
          Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by
        by_contra hd
        have h2 : (!![0, 1; 1, 0] - lam • !![1, 0; 0, 0] :
            Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
          rw [Matrix.rank_of_det_ne_zero hd]
          simp
        omega
      rw [hdet lam] at hdet0
      norm_num at hdet0
    by_cases hp : p.2.1 = 0
    · have hq : q.2.1 ≠ 0 := by
        intro hq
        have h00 := congrFun (congrFun hB 0) 0
        simp [hp, hq] at h00
      set lam := q.1 / q.2.1 with hlamdef
      have hq1 : q.1 = lam * q.2.1 := by
        rw [hlamdef]
        exact (div_mul_cancel₀ q.1 hq).symm
      refine key lam p.2.2 (p.1 - lam * p.2.1) hpR ?_
      rw [hA, hB, hq1]
      module
    · set lam := p.1 / p.2.1 with hlamdef
      have hp1 : p.1 = lam * p.2.1 := by
        rw [hlamdef]
        exact (div_mul_cancel₀ p.1 hp).symm
      refine key lam q.2.2 (q.1 - lam * q.2.1) hqR ?_
      rw [hA, hB, hp1]
      module
  · simp at hlen

/-- The W tensor, via its two slices. -/
def Wtensor : Holor ℂ [2, 2, 2] := ofSlices !![0, 1; 1, 0] !![1, 0; 0, 0]

theorem cprank_Wtensor : Wtensor.cprank = 3 := by
  apply le_antisymm (cprank_le_three_two_two_two Wtensor)
  by_contra hlt
  have hmax := cprankMax_mono (cprankMax_cprank Wtensor) (by omega : Wtensor.cprank ≤ 2)
  have hdec := hasDecomp_of_cprankMax hmax
  rw [Wtensor, slice_ofSlices_zero, slice_ofSlices_one] at hdec
  exact not_hasDecomp_two_W hdec

/-- The `[2, 2, 2]` case of the two-slice maximal-rank formula:
`2 + min 2 (2 / 2) = 3`. -/
theorem isMaxRank_two_two_two : IsMaxRank [2, 2, 2] 3 := by
  refine ⟨⟨Wtensor, cprank_Wtensor⟩, ?_⟩
  rintro r ⟨T, rfl⟩
  exact cprank_le_three_two_two_two T


/-- CP-rank bound in terms of slice decompositions, both directions. -/
theorem cprankMax_iff_hasDecomp {m n r : ℕ} (T : Holor ℂ [2, m, n]) :
    Holor.CPRankMax r T ↔ HasDecomp r (sliceMatrix T 0) (sliceMatrix T 1) :=
  ⟨hasDecomp_of_cprankMax, fun h => by
    rw [← ofSlices_sliceMatrix T]
    exact cprankMax_ofSlices_of_hasDecomp h⟩

#print axioms cprank_eq_rank
#print axioms cprankMax_iff_hasDecomp
#print axioms ofSlices_sliceMatrix
#print axioms cprank_le_rank_add_rank
#print axioms hasDecomp_of_cprankMax
#print axioms cprankMax_ofSlices_of_hasDecomp
#print axioms cprank_mode1_eq
#print axioms cprank_mode2_eq
#print axioms cprank_mode3_eq
#print axioms cprank_le_two_mul_min
#print axioms rank_le_one_of_det_eq_zero_fin_two
#print axioms exists_det_sub_smul_eq_zero_fin_two
#print axioms cprank_le_three_two_two_two
#print axioms cprank_Wtensor
#print axioms isMaxRank_two_two_two

end TensorRankTwo

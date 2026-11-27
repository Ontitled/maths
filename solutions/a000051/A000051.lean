import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Fin

open Finset Equiv

namespace Maths.OEIS.A000051

/-- The 0-1 matrix `B` with `B i j = 1` iff `i ≤ j + 1`. -/
def B (N : ℕ) : Matrix (Fin N) (Fin N) ℕ :=
  fun i j => if i.val ≤ j.val + 1 then 1 else 0

/-- Luschny's matrix from OEIS A000051: `B` with the `(0, n)` corner doubled. -/
def M (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
  fun i j => if i = 0 ∧ j = Fin.last n then 2 else B (n + 1) i j

/-- Permutations contributing to `permanent (B N)`: `σ i ≤ i + 1` for all `i`. -/
def Adm (N : ℕ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ => ∀ i, (σ i).val ≤ i.val + 1

lemma mem_Adm {N : ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ Adm N ↔ ∀ i, (σ i).val ≤ i.val + 1 := by
  simp [Adm]

/-- Extension map: `τ` on the first `j` indices, then the forced shift, then `j`. -/
def extFun {N : ℕ} (j : Fin (N + 1)) (τ : Equiv.Perm (Fin j.val)) :
    Fin (N + 1) → Fin (N + 1) :=
  fun i =>
    if h : i.val < j.val then Fin.castLE (by have := j.isLt; omega) (τ ⟨i.val, h⟩)
    else if _ : i.val < N then ⟨i.val + 1, by have := i.isLt; omega⟩
    else j

/-- Inverse of `extFun`. -/
def invFun {N : ℕ} (j : Fin (N + 1)) (τ : Equiv.Perm (Fin j.val)) :
    Fin (N + 1) → Fin (N + 1) :=
  fun v =>
    if h : v.val < j.val then Fin.castLE (by have := j.isLt; omega) (τ.symm ⟨v.val, h⟩)
    else if _ : v.val = j.val then Fin.last N
    else ⟨v.val - 1, by have := v.isLt; omega⟩

lemma extFun_val_lt {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)}
    {i : Fin (N + 1)} (h : i.val < j.val) :
    (extFun j τ i).val = (τ ⟨i.val, h⟩).val := by
  simp [extFun, h]

lemma extFun_val_mid {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)}
    {i : Fin (N + 1)} (h1 : j.val ≤ i.val) (h2 : i.val < N) :
    (extFun j τ i).val = i.val + 1 := by
  simp [extFun, not_lt.mpr h1, h2]

lemma extFun_last {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)} :
    extFun j τ (Fin.last N) = j := by
  apply Fin.ext
  simp [extFun, show ¬ N < j.val from by have := j.isLt; omega]

lemma invFun_val_lt {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)}
    {v : Fin (N + 1)} (h : v.val < j.val) :
    (invFun j τ v).val = (τ.symm ⟨v.val, h⟩).val := by
  simp [invFun, h]

lemma invFun_eq {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)}
    {v : Fin (N + 1)} (h : v.val = j.val) :
    invFun j τ v = Fin.last N := by
  simp [invFun, h, not_lt.mpr h.ge]

lemma invFun_val_gt {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)}
    {v : Fin (N + 1)} (h : j.val < v.val) :
    (invFun j τ v).val = v.val - 1 := by
  simp [invFun, not_lt.mpr h.le, ne_of_gt h]

lemma invFun_extFun {N : ℕ} (j : Fin (N + 1)) (τ : Equiv.Perm (Fin j.val)) :
    Function.LeftInverse (invFun j τ) (extFun j τ) := by
  intro i
  apply Fin.ext
  by_cases h : i.val < j.val
  · have hlt : (extFun j τ i).val < j.val := by
      rw [extFun_val_lt h]; exact (τ ⟨i.val, h⟩).isLt
    rw [invFun_val_lt hlt]
    have h1 : (⟨(extFun j τ i).val, hlt⟩ : Fin j.val) = τ ⟨i.val, h⟩ :=
      Fin.ext (extFun_val_lt h)
    rw [h1]
    simp
  · by_cases h2 : i.val < N
    · have hgt : j.val < (extFun j τ i).val := by
        rw [extFun_val_mid (not_lt.mp h) h2]; omega
      rw [invFun_val_gt hgt, extFun_val_mid (not_lt.mp h) h2]
      omega
    · have hi : i = Fin.last N := by
        apply Fin.ext
        simp
        have := i.isLt
        omega
      rw [hi, extFun_last, invFun_eq rfl]

lemma extFun_invFun {N : ℕ} (j : Fin (N + 1)) (τ : Equiv.Perm (Fin j.val)) :
    Function.RightInverse (invFun j τ) (extFun j τ) := by
  intro v
  apply Fin.ext
  by_cases h : v.val < j.val
  · have hlt : (invFun j τ v).val < j.val := by
      rw [invFun_val_lt h]; exact (τ.symm ⟨v.val, h⟩).isLt
    rw [extFun_val_lt hlt]
    have h1 : (⟨(invFun j τ v).val, hlt⟩ : Fin j.val) = τ.symm ⟨v.val, h⟩ :=
      Fin.ext (invFun_val_lt h)
    rw [h1]
    simp
  · by_cases h2 : v.val = j.val
    · rw [invFun_eq h2, extFun_last]
      exact h2.symm
    · have hgt : j.val < v.val := lt_of_le_of_ne (not_lt.mp h) (Ne.symm h2)
      have hmid1 : j.val ≤ (invFun j τ v).val := by
        rw [invFun_val_gt hgt]; omega
      have hmid2 : (invFun j τ v).val < N := by
        rw [invFun_val_gt hgt]
        have := v.isLt
        omega
      rw [extFun_val_mid hmid1 hmid2, invFun_val_gt hgt]
      omega

/-- The extension permutation. -/
def extPerm {N : ℕ} (j : Fin (N + 1)) (τ : Equiv.Perm (Fin j.val)) :
    Equiv.Perm (Fin (N + 1)) :=
  ⟨extFun j τ, invFun j τ, invFun_extFun j τ, extFun_invFun j τ⟩

lemma extPerm_last {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)} :
    extPerm j τ (Fin.last N) = j :=
  extFun_last

lemma extPerm_adm {N : ℕ} {j : Fin (N + 1)} {τ : Equiv.Perm (Fin j.val)}
    (hτ : τ ∈ Adm j.val) : extPerm j τ ∈ Adm (N + 1) := by
  rw [mem_Adm] at hτ ⊢
  intro i
  change (extFun j τ i).val ≤ i.val + 1
  by_cases h : i.val < j.val
  · rw [extFun_val_lt h]
    have := hτ ⟨i.val, h⟩
    simp at this ⊢
    omega
  · by_cases h2 : i.val < N
    · rw [extFun_val_mid (not_lt.mp h) h2]
    · have hi : i = Fin.last N := by
        apply Fin.ext
        simp
        have := i.isLt
        omega
      rw [hi, extFun_last]
      simp

lemma restrict_lt {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {j : Fin (N + 1)}
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j) (i : Fin j.val) :
    (σ (Fin.castLE j.isLt.le i)).val < j.val := by
  have hle := hσ (Fin.castLE j.isLt.le i)
  simp only [Fin.val_castLE] at hle
  have hne : (σ (Fin.castLE j.isLt.le i)).val ≠ j.val := by
    intro hval
    have heq : σ (Fin.castLE j.isLt.le i) = σ (Fin.last N) := by
      rw [hj]; exact Fin.ext hval
    have h2 := σ.injective heq
    have h3 : i.val = N := by
      have := congrArg Fin.val h2
      simpa using this
    have := i.isLt
    have := j.isLt
    omega
  omega

/-- Restriction of `σ` to the first `j` indices. -/
def restrictFun {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1))
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j) :
    Fin j.val → Fin j.val :=
  fun i => ⟨(σ (Fin.castLE j.isLt.le i)).val, restrict_lt hσ hj i⟩

lemma restrictFun_injective {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1))
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j) :
    Function.Injective (restrictFun σ j hσ hj) := by
  intro a b hab
  apply Fin.ext
  have hv : (restrictFun σ j hσ hj a).val = (restrictFun σ j hσ hj b).val :=
    congrArg Fin.val hab
  have h1 : σ (Fin.castLE j.isLt.le a) = σ (Fin.castLE j.isLt.le b) :=
    Fin.ext hv
  have h2 := σ.injective h1
  have := congrArg Fin.val h2
  simpa using this

/-- The restriction permutation. -/
noncomputable def restrictPerm {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1))
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j) :
    Equiv.Perm (Fin j.val) :=
  Equiv.ofBijective _ (restrictFun_injective σ j hσ hj).bijective_of_finite

lemma restrictPerm_val {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1))
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j) (i : Fin j.val) :
    (restrictPerm σ j hσ hj i).val = (σ (Fin.castLE j.isLt.le i)).val :=
  rfl

lemma restrictPerm_adm {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1))
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j) :
    restrictPerm σ j hσ hj ∈ Adm j.val := by
  rw [mem_Adm]
  intro i
  rw [restrictPerm_val]
  have := hσ (Fin.castLE j.isLt.le i)
  simpa using this

/-- Descending forcing: on the tail `j ≤ i < N`, admissibility forces `σ i = i + 1`. -/
lemma forced {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {j : Fin (N + 1)}
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j)
    {i : Fin (N + 1)} (h1 : j.val ≤ i.val) (h2 : i.val < N) :
    (σ i).val = i.val + 1 := by
  have hσi_ne : σ i ≠ j := by
    intro hEq
    have : i = Fin.last N := σ.injective (hEq.trans hj.symm)
    have := congrArg Fin.val this
    simp at this
    omega
  by_cases hlt : (σ i).val < i.val + 1
  · exfalso
    set A := Finset.Iio i with hA
    set Bset := (Finset.Iio ⟨i.val + 1, by omega⟩).erase j with hB
    have hcardA : A.card = i.val := by
      rw [hA]
      exact Fin.card_Iio i
    have hjB : j ∈ Finset.Iio ⟨i.val + 1, by omega⟩ := by
      simp only [Finset.mem_Iio]
      show j.val < i.val + 1
      omega
    have hcardB : Bset.card = i.val := by
      rw [Finset.card_erase_of_mem hjB, Fin.card_Iio]
      simp
    have hsub : A.image σ ⊆ Bset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simp only [hA, Finset.mem_Iio] at hx
      simp only [hB, Finset.mem_erase, Finset.mem_Iio]
      constructor
      · intro hEq
        have : x = Fin.last N := σ.injective (hEq.trans hj.symm)
        have := congrArg Fin.val this
        simp at this
        omega
      · show (σ x).val < i.val + 1
        have := hσ x
        omega
    have himage : A.image σ = Bset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcardB, Finset.card_image_of_injective _ σ.injective, hcardA])
    have hmem : σ i ∈ Bset := by
      simp only [hB, Finset.mem_erase, Finset.mem_Iio]
      exact ⟨hσi_ne, hlt⟩
    rw [← himage] at hmem
    obtain ⟨x, hx, hxσ⟩ := Finset.mem_image.mp hmem
    simp only [hA, Finset.mem_Iio] at hx
    have : x = i := σ.injective hxσ
    omega
  · have := hσ i
    omega

lemma ext_restrict {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1))
    (hσ : ∀ i, (σ i).val ≤ i.val + 1) (hj : σ (Fin.last N) = j) :
    extPerm j (restrictPerm σ j hσ hj) = σ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  change (extFun j (restrictPerm σ j hσ hj) i).val = (σ i).val
  by_cases h : i.val < j.val
  · rw [extFun_val_lt h, restrictPerm_val]
    have hcast : Fin.castLE j.isLt.le ⟨i.val, h⟩ = i := Fin.ext rfl
    rw [hcast]
  · by_cases h2 : i.val < N
    · rw [extFun_val_mid (not_lt.mp h) h2, forced hσ hj (not_lt.mp h) h2]
    · have hi : i = Fin.last N := by
        apply Fin.ext
        simp
        have := i.isLt
        omega
      rw [hi, extFun_last, hj]

lemma restrict_ext {N : ℕ} (j : Fin (N + 1)) (τ : Equiv.Perm (Fin j.val))
    (hτ : τ ∈ Adm j.val) :
    restrictPerm (extPerm j τ) j (mem_Adm.mp (extPerm_adm hτ)) extPerm_last = τ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [restrictPerm_val]
  have hlt : (Fin.castLE j.isLt.le i).val < j.val := by
    simp only [Fin.val_castLE]
    exact i.isLt
  change (extFun j τ (Fin.castLE j.isLt.le i)).val = (τ i).val
  rw [extFun_val_lt hlt]
  have hcast : (⟨(Fin.castLE j.isLt.le i).val, hlt⟩ : Fin j.val) = i := Fin.ext rfl
  rw [hcast]

/-- The fiber over `σ (last) = j` is in bijection with `Adm j`. -/
lemma card_fiber {N : ℕ} (j : Fin (N + 1)) :
    ((Adm (N + 1)).filter (fun σ => σ (Fin.last N) = j)).card = (Adm j.val).card := by
  refine Finset.card_bij' (fun σ hσ =>
    restrictPerm σ j (mem_Adm.mp (Finset.mem_filter.mp hσ).1) (Finset.mem_filter.mp hσ).2)
    (fun τ _ => extPerm j τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact restrictPerm_adm σ j _ _
  · intro τ hτ
    exact Finset.mem_filter.mpr ⟨extPerm_adm hτ, extPerm_last⟩
  · intro σ hσ
    exact ext_restrict σ j _ _
  · intro τ hτ
    exact restrict_ext j τ hτ

lemma card_Adm_succ (N : ℕ) :
    (Adm (N + 1)).card = ∑ j : Fin (N + 1), (Adm j.val).card := by
  rw [Finset.card_eq_sum_card_fiberwise (fun σ _ => Finset.mem_univ (σ (Fin.last N)))]
  exact Finset.sum_congr rfl (fun j _ => card_fiber j)

lemma card_Adm_zero : (Adm 0).card = 1 := by
  simp [Adm]

lemma sum_aux (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (if k = 0 then 1 else 2 ^ (k - 1)) = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp
    rw [pow_succ]
    omega

lemma card_Adm_pow : ∀ n, (Adm (n + 1)).card = 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [card_Adm_succ, Fin.sum_univ_eq_sum_range (fun k => (Adm k).card) (n + 1)]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (Adm k).card = if k = 0 then 1 else 2 ^ (k - 1) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [card_Adm_zero]
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [ih m (by simp at hk; omega)]
        simp
    rw [Finset.sum_congr rfl hterm, sum_aux]

lemma prod_B {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∏ i, B N (σ i) i = if (∀ i, (σ i).val ≤ i.val + 1) then 1 else 0 := by
  by_cases h : ∀ i, (σ i).val ≤ i.val + 1
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i _ => by simp [B, h i])
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [B, not_le.mpr hi])

lemma permanent_B (N : ℕ) : (B N).permanent = (Adm N).card := by
  rw [Matrix.permanent]
  simp_rw [prod_B]
  rw [Finset.sum_boole]
  simp [Adm]

lemma prod_M {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    ∏ i, M n (σ i) i =
      ∏ i, B (n + 1) (σ i) i +
        (if σ (Fin.last n) = 0 then ∏ i, B (n + 1) (σ i) i else 0) := by
  have herase : ∏ i ∈ Finset.univ.erase (Fin.last n), M n (σ i) i =
      ∏ i ∈ Finset.univ.erase (Fin.last n), B (n + 1) (σ i) i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    simp [M, hi]
  have hBlast : B (n + 1) (σ (Fin.last n)) (Fin.last n) = 1 := by
    have h : (σ (Fin.last n)).val ≤ (Fin.last n).val + 1 := by
      have := (σ (Fin.last n)).isLt
      simp at this ⊢
    simp [B, h]
  have hMlast : M n (σ (Fin.last n)) (Fin.last n) =
      if σ (Fin.last n) = 0 then 2 else 1 := by
    by_cases h : σ (Fin.last n) = 0
    · simp [M, h]
    · simp [M, h, hBlast]
  calc ∏ i, M n (σ i) i
      = M n (σ (Fin.last n)) (Fin.last n) *
          ∏ i ∈ Finset.univ.erase (Fin.last n), M n (σ i) i :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
    _ = (if σ (Fin.last n) = 0 then 2 else 1) *
          ∏ i ∈ Finset.univ.erase (Fin.last n), B (n + 1) (σ i) i := by
        rw [hMlast, herase]
    _ = ∏ i, B (n + 1) (σ i) i +
          (if σ (Fin.last n) = 0 then ∏ i, B (n + 1) (σ i) i else 0) := by
        have hBprod : ∏ i, B (n + 1) (σ i) i =
            ∏ i ∈ Finset.univ.erase (Fin.last n), B (n + 1) (σ i) i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last n)), hBlast, one_mul]
        by_cases h : σ (Fin.last n) = 0
        · rw [if_pos h, if_pos h, ← hBprod]
          omega
        · rw [if_neg h, if_neg h, ← hBprod]
          simp

/-- Main theorem: Luschny's permanent identity from OEIS A000051. -/
theorem permanent_M (n : ℕ) : (M n).permanent = 2 ^ n + 1 := by
  have hcorner :
      ∑ σ : Equiv.Perm (Fin (n + 1)),
          (if σ (Fin.last n) = 0 then ∏ i, B (n + 1) (σ i) i else 0) = 1 := by
    have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
        (if σ (Fin.last n) = 0 then ∏ i, B (n + 1) (σ i) i else 0) =
          if (∀ i, (σ i).val ≤ i.val + 1) ∧ σ (Fin.last n) = 0 then 1 else 0 := by
      intro σ
      rw [prod_B]
      by_cases h1 : σ (Fin.last n) = 0 <;> by_cases h2 : ∀ i, (σ i).val ≤ i.val + 1 <;>
        simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (n + 1)) =>
          (∀ i, (σ i).val ≤ i.val + 1) ∧ σ (Fin.last n) = 0)) =
        (Adm (n + 1)).filter (fun σ => σ (Fin.last n) = 0) := by
      ext σ
      simp [Adm]
    rw [this, card_fiber]
    simp [card_Adm_zero]
  calc (M n).permanent
      = ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, M n (σ i) i := rfl
    _ = (∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, B (n + 1) (σ i) i) +
          ∑ σ : Equiv.Perm (Fin (n + 1)),
            (if σ (Fin.last n) = 0 then ∏ i, B (n + 1) (σ i) i else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun σ _ => prod_M σ)
    _ = 2 ^ n + 1 := by
        rw [hcorner]
        have : (∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, B (n + 1) (σ i) i) =
            (B (n + 1)).permanent := rfl
        rw [this, permanent_B, card_Adm_pow]

end Maths.OEIS.A000051

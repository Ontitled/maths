import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

open Finset

namespace Maths.OEIS.Menage

/-- Kaplansky–Riordan coefficient `c(n,k)` in integer form:
`c(n,k) = (C(2n-k,k) + C(2n-k-1,2n-2k)) * (n-k)!` for `k ≤ n`, else `0`.
This equals `(2n/(2n-k)) * C(2n-k,k) * (n-k)!` because
`C(2n-k-1,2n-2k) = C(2n-k-1,k-1)` for `k ≤ n`. -/
def menageCoeff (n k : ℕ) : ℕ :=
  if k ≤ n then
    (Nat.choose (2 * n - k) k + Nat.choose (2 * n - k - 1) (2 * n - 2 * k)) *
      Nat.factorial (n - k)
  else 0

/-- Coefficient of `t^r` in the ménage hit polynomial
`U_n(t) = ∑ k, c(n,k) * (t-1)^k`. -/
def aR (r n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc r n,
    (-1 : ℤ) ^ (k - r) * (Nat.choose k r : ℤ) * (menageCoeff n k : ℤ)

/-- OEIS A000033: coefficient of `t^2`. -/
def a33 (n : ℕ) : ℤ := aR 2 n

/-- OEIS A000159: coefficient of `t^3`. -/
def a159 (n : ℕ) : ℤ := aR 3 n

lemma menageCoeff_eq_jform {n j : ℕ} (hj : j ≤ n) :
    menageCoeff n (n - j) =
      (Nat.choose (n + j) (2 * j) + Nat.choose (n + j - 1) (2 * j)) *
        Nat.factorial j := by
  unfold menageCoeff
  rw [if_pos (Nat.sub_le n j)]
  have h1 : 2 * n - (n - j) = n + j := by omega
  have h2 : 2 * n - 2 * (n - j) = 2 * j := by omega
  have h3 : n - (n - j) = j := by omega
  have h4 : Nat.choose (n + j) (n - j) = Nat.choose (n + j) (2 * j) := by
    have hsymm := Nat.choose_symm (n := n + j) (k := 2 * j) (by omega)
    have h5 : n + j - 2 * j = n - j := by omega
    rw [h5] at hsymm
    exact hsymm
  rw [h1, h2, h3, h4]

/-- The matching-count factor `C(n+j,2j) + C(n+j-1,2j)` in `ZMod p`. -/
def GZ (p n j : ℕ) : ZMod p :=
  ((Nat.choose (n + j) (2 * j) + Nat.choose (n + j - 1) (2 * j) : ℕ) : ZMod p)

/-- The `j`-indexed summand in `ZMod p` after reindexing `j = n - k`. -/
def termZ (p r n j : ℕ) : ZMod p :=
  (-1 : ZMod p) ^ (n + j + r) * (Nat.choose (n - j) r : ZMod p) *
    GZ p n j * (Nat.factorial j : ZMod p)

lemma neg_one_pow_add_two_mul (a j : ℕ) : (-1 : ℤ) ^ (a + 2 * j) = (-1 : ℤ) ^ a := by
  rw [pow_add, pow_mul]
  simp

lemma aR_eq_sum_range {r n : ℕ} (hr : 0 < r) :
    aR r n = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n + j + r) * (Nat.choose (n - j) r : ℤ) *
        (((Nat.choose (n + j) (2 * j) + Nat.choose (n + j - 1) (2 * j)) *
          Nat.factorial j : ℕ) : ℤ) := by
  have step1 : aR r n = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (k + r) * (Nat.choose k r : ℤ) * (menageCoeff n k : ℤ) := by
    unfold aR
    have hsign : ∀ k ∈ Finset.Icc r n,
        (-1 : ℤ) ^ (k - r) * (Nat.choose k r : ℤ) * (menageCoeff n k : ℤ) =
          (-1 : ℤ) ^ (k + r) * (Nat.choose k r : ℤ) * (menageCoeff n k : ℤ) := by
      intro k hk
      have hkr : r ≤ k := (Finset.mem_Icc.mp hk).1
      have hexp : k + r = (k - r) + 2 * r := by omega
      rw [hexp, neg_one_pow_add_two_mul]
    rw [Finset.sum_congr rfl hsign]
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    · intro k hk hknot
      have hkr : k < r := by
        by_contra h
        push_neg at h
        exact hknot (Finset.mem_Icc.mpr ⟨h, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)
      rw [Nat.choose_eq_zero_of_lt hkr]
      simp
  rw [step1]
  have step2 := Finset.sum_range_reflect
    (fun k => (-1 : ℤ) ^ (k + r) * (Nat.choose k r : ℤ) * (menageCoeff n k : ℤ)) (n + 1)
  rw [← step2]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx : n + 1 - 1 - j = n - j := by omega
  rw [hidx, menageCoeff_eq_jform hjn]
  have hexp : n + j + r = (n - j + r) + 2 * j := by omega
  rw [hexp, neg_one_pow_add_two_mul]

lemma termZ_eq_zero_of_ge_p {p r n j : ℕ} (hp : p.Prime) (hj : p ≤ j) :
    termZ p r n j = 0 := by
  unfold termZ
  have hfact : (Nat.factorial j : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hp.pos hj)
  rw [hfact, mul_zero]

lemma termZ_eq_zero_of_gt_n {p r n j : ℕ} (hr : 0 < r) (hj : n + 1 ≤ j) :
    termZ p r n j = 0 := by
  unfold termZ
  have hsub : n - j = 0 := Nat.sub_eq_zero_of_le (by omega)
  rw [hsub, Nat.choose_eq_zero_of_lt hr]
  simp

lemma cast_aR_eq_sum_range_p {p r n : ℕ} (hp : p.Prime) (hr : 0 < r) :
    ((aR r n : ℤ) : ZMod p) = ∑ j ∈ Finset.range p, termZ p r n j := by
  rw [aR_eq_sum_range hr]
  push_cast
  have hsum : ∑ j ∈ Finset.range (n + 1),
        (-1 : ZMod p) ^ (n + j + r) * (Nat.choose (n - j) r : ZMod p) *
          (((Nat.choose (n + j) (2 * j) : ZMod p) +
            (Nat.choose (n + j - 1) (2 * j) : ZMod p)) *
            (Nat.factorial j : ZMod p)) =
      ∑ j ∈ Finset.range (n + 1), termZ p r n j := by
    apply Finset.sum_congr rfl
    intro j _
    unfold termZ GZ
    push_cast
    ring
  rw [hsum]
  have h1 : ∑ j ∈ Finset.range (n + 1), termZ p r n j =
      ∑ j ∈ Finset.range (n + 1 + p), termZ p r n j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hjnot
    exact termZ_eq_zero_of_gt_n hr
      (Nat.le_of_not_lt (fun h => hjnot (Finset.mem_range.mpr h)))
  have h2 : ∑ j ∈ Finset.range p, termZ p r n j =
      ∑ j ∈ Finset.range (n + 1 + p), termZ p r n j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hjnot
    exact termZ_eq_zero_of_ge_p hp
      (Nat.le_of_not_lt (fun h => hjnot (Finset.mem_range.mpr h)))
  rw [h1, h2]

lemma choose_cast_lucas {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    (Nat.choose m k : ZMod p) =
      (Nat.choose (m % p) (k % p) : ZMod p) *
        (Nat.choose (m / p) (k / p) : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := k) (p := p)
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at h2
  exact h2

lemma choose_r_eq_mod {p r : ℕ} (hp : p.Prime) (hr : r < p) (m : ℕ) :
    (Nat.choose m r : ZMod p) = (Nat.choose (m % p) r : ZMod p) := by
  rw [choose_cast_lucas hp, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
  simp

lemma choose_add_p {p : ℕ} (hp : p.Prime) (m k : ℕ) (hk : k < 2 * p) :
    (Nat.choose (m + p) k : ZMod p) =
      (Nat.choose m k : ZMod p) +
        (if p ≤ k then (Nat.choose (m % p) (k - p) : ZMod p) else 0) := by
  have hmod : (m + p) % p = m % p := Nat.add_mod_right m p
  have hdiv : (m + p) / p = m / p + 1 := by
    have h : m + p = m + p * 1 := by ring
    rw [h, Nat.add_mul_div_left m 1 hp.pos]
  rw [choose_cast_lucas hp (m + p) k, hmod, hdiv, choose_cast_lucas hp m k]
  by_cases hk1 : p ≤ k
  · have hkdiv : k / p = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hk1) (by simpa using hk)
    have hkmod : k % p = k - p := by
      rw [Nat.mod_eq_sub_mod hk1, Nat.mod_eq_of_lt (by omega)]
    rw [hkdiv, hkmod]
    simp only [hk1, if_true, Nat.choose_one_right]
    push_cast
    ring
  · have hklt : k < p := Nat.lt_of_not_le hk1
    rw [Nat.div_eq_of_lt hklt, Nat.mod_eq_of_lt hklt]
    simp [hk1]

/-- The shift defect of `GZ` under `n ↦ n + p`; depends only on `n % p`. -/
def DeltaZ (p n j : ℕ) : ZMod p :=
  if p ≤ 2 * j then
    (Nat.choose ((n + j) % p) (2 * j - p) : ZMod p) +
      (Nat.choose ((n + j - 1) % p) (2 * j - p) : ZMod p)
  else 0

lemma GZ_add_p {p n j : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hj : j < p) :
    GZ p (n + p) j = GZ p n j + DeltaZ p n j := by
  have h1 : n + p + j = (n + j) + p := by omega
  have h2 : n + p + j - 1 = (n + j - 1) + p := by omega
  unfold GZ DeltaZ
  rw [h2, h1]
  push_cast
  rw [choose_add_p hp (n + j) (2 * j) (by omega),
    choose_add_p hp (n + j - 1) (2 * j) (by omega)]
  by_cases h : p ≤ 2 * j <;> simp [h] <;> ring

lemma DeltaZ_add_p {p n j : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    DeltaZ p (n + p) j = DeltaZ p n j := by
  have h1 : (n + p + j) % p = (n + j) % p := by
    have e : n + p + j = (n + j) + p := by omega
    rw [e, Nat.add_mod_right]
  have h2 : (n + p + j - 1) % p = (n + j - 1) % p := by
    have e : n + p + j - 1 = (n + j - 1) + p := by omega
    rw [e, Nat.add_mod_right]
  unfold DeltaZ
  rw [h1, h2]

lemma GZ_eq_zero_of_lt {p n j : ℕ} (h : n < j) : GZ p n j = 0 := by
  unfold GZ
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma choose_sub_mul_GZ {p r n j : ℕ} (hp : p.Prime) (hr : r < p) :
    (Nat.choose (n - j) r : ZMod p) * GZ p n j =
      (Nat.choose ((n + p - j) % p) r : ZMod p) * GZ p n j := by
  by_cases hjn : j ≤ n
  · have hmod : (n - j) % p = (n + p - j) % p := by
      have e : n + p - j = (n - j) + p := by omega
      rw [e, Nat.add_mod_right]
    rw [choose_r_eq_mod hp hr (n - j), hmod]
  · have hlt : n < j := Nat.lt_of_not_le hjn
    rw [GZ_eq_zero_of_lt hlt, mul_zero, mul_zero]

/-- The `q`-independent defect in `termZ (n+p) + termZ n`. -/
def DZ (p r n j : ℕ) : ZMod p :=
  (-1 : ZMod p) ^ (j + r) * (Nat.choose ((n + p - j) % p) r : ZMod p) *
    DeltaZ p n j * (Nat.factorial j : ZMod p)

lemma DZ_add_p {p r n j : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hj : j < p) :
    DZ p r (n + p) j = DZ p r n j := by
  have hmod : (n + p + p - j) % p = (n + p - j) % p := by
    have e : n + p + p - j = (n + p - j) + p := by omega
    rw [e, Nat.add_mod_right]
  unfold DZ
  rw [hmod, DeltaZ_add_p hp hn]

lemma neg_one_pow_odd {p : ℕ} (h : Odd p) : (-1 : ZMod p) ^ p = -1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, pow_add, pow_mul]
  simp

lemma termZ_add_p_add {p r n j : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hr : r < p) (hn : 1 ≤ n) (hj : j < p) :
    termZ p r (n + p) j + termZ p r n j =
      - (-1 : ZMod p) ^ n * DZ p r n j := by
  have hT : ∀ m : ℕ, termZ p r m j =
      (-1 : ZMod p) ^ m * ((-1 : ZMod p) ^ (j + r) *
        ((Nat.choose (m - j) r : ZMod p) * GZ p m j) *
        (Nat.factorial j : ZMod p)) := by
    intro m
    unfold termZ
    rw [show m + j + r = m + (j + r) by omega, pow_add]
    ring
  have hsign : (-1 : ZMod p) ^ (n + p) = - (-1 : ZMod p) ^ n := by
    rw [pow_add, neg_one_pow_odd hpodd]
    ring
  have hu : (Nat.choose (n - j) r : ZMod p) * GZ p n j =
      (Nat.choose ((n + p - j) % p) r : ZMod p) * GZ p n j :=
    choose_sub_mul_GZ hp hr
  have hu' : (Nat.choose (n + p - j) r : ZMod p) * GZ p (n + p) j =
      (Nat.choose ((n + p - j) % p) r : ZMod p) * GZ p (n + p) j := by
    rw [choose_r_eq_mod hp hr (n + p - j)]
  rw [hT (n + p), hT n, hsign, hu', hu, GZ_add_p hp hn hj]
  unfold DZ
  ring

lemma termZ_operator_odd {p r n j : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hr : r < p) (hn : 1 ≤ n) (hj : j < p) :
    termZ p r n j + 2 * termZ p r (n + p) j + termZ p r (n + 2 * p) j = 0 := by
  have h1 := termZ_add_p_add hp hpodd hr hn hj
  have h2 := termZ_add_p_add hp hpodd hr (n := n + p) (by omega) hj
  have hsign : (-1 : ZMod p) ^ (n + p) = - (-1 : ZMod p) ^ n := by
    rw [pow_add, neg_one_pow_odd hpodd]
    ring
  rw [show n + p + p = n + 2 * p by omega, DZ_add_p hp hn hj, hsign] at h2
  have hsum : termZ p r n j + 2 * termZ p r (n + p) j + termZ p r (n + 2 * p) j =
      (termZ p r (n + p) j + termZ p r n j) +
        (termZ p r (n + 2 * p) j + termZ p r (n + p) j) := by ring
  rw [hsum, h1, h2]
  simp

lemma choose_mod2_add4 (m k : ℕ) (hk : k < 4) :
    (Nat.choose (m + 4) k : ZMod 2) = (Nat.choose m k : ZMod 2) := by
  have hp2 : (2 : ℕ).Prime := Nat.prime_two
  rw [choose_cast_lucas hp2 (m + 4) k, choose_cast_lucas hp2 m k]
  have hmod : (m + 4) % 2 = m % 2 := by omega
  have hdiv : (m + 4) / 2 = m / 2 + 2 := by omega
  rw [hmod, hdiv]
  have hk2 : k / 2 = 0 ∨ k / 2 = 1 := by omega
  rcases hk2 with h | h
  · rw [h]
    simp
  · rw [h]
    simp only [Nat.choose_one_right]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide]
    simp

lemma termZ_add_four {r n j : ℕ} (hr : r < 4) (hn : 1 ≤ n) (hj : j < 2) :
    termZ 2 r (n + 4) j = termZ 2 r n j := by
  unfold termZ GZ
  have hsign : (-1 : ZMod 2) ^ (n + 4 + j + r) = (-1 : ZMod 2) ^ (n + j + r) := by
    rw [show n + 4 + j + r = (n + j + r) + 4 by omega, pow_add]
    norm_num
  have hsub : n + 4 - j = (n - j) + 4 := by omega
  have h1 : n + 4 + j = (n + j) + 4 := by omega
  have h2 : n + 4 + j - 1 = (n + j - 1) + 4 := by omega
  rw [hsign, hsub, h2, h1, choose_mod2_add4 (n - j) r hr]
  push_cast
  rw [choose_mod2_add4 (n + j) (2 * j) (by omega),
    choose_mod2_add4 (n + j - 1) (2 * j) (by omega)]

lemma termZ_operator_two {r n j : ℕ} (hr : r < 4) (hn : 1 ≤ n) (hj : j < 2) :
    termZ 2 r n j + 2 * termZ 2 r (n + 2) j + termZ 2 r (n + 4) j = 0 := by
  rw [termZ_add_four hr hn hj]
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2, ← two_mul]

theorem a33_menage_divisibility {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    (p : ℤ) ∣ a33 n + 2 * a33 (n + p) + a33 (n + 2 * p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ∀ m : ℕ, ((a33 m : ℤ) : ZMod p) =
      ∑ j ∈ Finset.range p, termZ p 2 m j :=
    fun m => cast_aR_eq_sum_range_p hp (by norm_num)
  push_cast
  rw [hcast n, hcast (n + p), hcast (n + 2 * p), Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  have hjp : j < p := Finset.mem_range.mp hj
  by_cases hp2 : p = 2
  · subst hp2
    exact termZ_operator_two (by norm_num) hn hjp
  · exact termZ_operator_odd hp (hp.odd_of_ne_two hp2)
      (by have := hp.two_le; omega) hn hjp

theorem a159_menage_divisibility {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hp3 : p ≠ 3) :
    (p : ℤ) ∣ a159 n + 2 * a159 (n + p) + a159 (n + 2 * p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ∀ m : ℕ, ((a159 m : ℤ) : ZMod p) =
      ∑ j ∈ Finset.range p, termZ p 3 m j :=
    fun m => cast_aR_eq_sum_range_p hp (by norm_num)
  push_cast
  rw [hcast n, hcast (n + p), hcast (n + 2 * p), Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  have hjp : j < p := Finset.mem_range.mp hj
  by_cases hp2 : p = 2
  · subst hp2
    exact termZ_operator_two (by norm_num) (by omega) hjp
  · exact termZ_operator_odd hp (hp.odd_of_ne_two hp2)
      (by have := hp.two_le; omega) (by omega) hjp

end Maths.OEIS.Menage

import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.IntervalCases

open Finset

namespace Arxiv.«2607.05739»

def gaussProd (n : ℕ) : GaussianInt := ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)

def A (n : ℕ) : ℤ := (gaussProd n).re

def B (n : ℕ) : ℤ := (gaussProd n).im

noncomputable def x (n : ℕ) : ℚ := (B n : ℚ) / (A n : ℚ)

theorem gaussProd_succ (n : ℕ) (hn : 1 ≤ n) :
    gaussProd (n + 1) = gaussProd n * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ := by
  unfold gaussProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem A_succ (n : ℕ) (hn : 1 ≤ n) :
    A (n + 1) = A n - (n + 1 : ℤ) * B n := by
  simp [A, B, gaussProd_succ n hn, Zsqrtd.re_mul]
  ring

theorem B_succ (n : ℕ) (hn : 1 ≤ n) :
    B (n + 1) = B n + (n + 1 : ℤ) * A n := by
  simp [A, B, gaussProd_succ n hn, Zsqrtd.im_mul]
  ring

theorem A_add_three (n : ℕ) (hn : 1 ≤ n) :
    A (n + 3) =
      (1 - (((n : ℤ) + 1) * ((n : ℤ) + 2) + ((n : ℤ) + 1) * ((n : ℤ) + 3)
        + ((n : ℤ) + 2) * ((n : ℤ) + 3))) * A n
      - ((((n : ℤ) + 1) + ((n : ℤ) + 2) + ((n : ℤ) + 3))
        - ((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)) * B n := by
  rw [show n + 3 = (n + 2) + 1 from rfl, A_succ (n + 2) (by omega),
    show n + 2 = (n + 1) + 1 from rfl, A_succ (n + 1) (by omega),
    B_succ (n + 1) (by omega), A_succ n hn, B_succ n hn]
  push_cast
  ring

theorem A_add_three_zmod (n : ℕ) (hn : 1 ≤ n) :
    (A (n + 3) : ZMod 3) = -(A n : ZMod 3) := by
  have hs1 : ((n : ZMod 3) + 1) + ((n : ZMod 3) + 2) + ((n : ZMod 3) + 3) = 0 := by
    have h : ∀ a : ZMod 3, (a + 1) + (a + 2) + (a + 3) = 0 := by decide
    exact h _
  have hs2 : ((n : ZMod 3) + 1) * ((n : ZMod 3) + 2)
      + ((n : ZMod 3) + 1) * ((n : ZMod 3) + 3)
      + ((n : ZMod 3) + 2) * ((n : ZMod 3) + 3) = 2 := by
    have h : ∀ a : ZMod 3, (a + 1) * (a + 2) + (a + 1) * (a + 3) + (a + 2) * (a + 3) = 2 := by
      decide
    exact h _
  have hs3 : ((n : ZMod 3) + 1) * ((n : ZMod 3) + 2) * ((n : ZMod 3) + 3) = 0 := by
    have h : ∀ a : ZMod 3, (a + 1) * (a + 2) * (a + 3) = 0 := by decide
    exact h _
  have h := congrArg (fun z : ℤ => (z : ZMod 3)) (A_add_three n hn)
  push_cast at h
  rw [hs1, hs2, hs3] at h
  calc (A (n + 3) : ZMod 3)
      = (1 - 2) * (A n : ZMod 3) - (0 - 0) * (B n : ZMod 3) := h
    _ = -(A n : ZMod 3) := by norm_num

theorem A_ne_zero (n : ℕ) (hn : 1 ≤ n) : A n ≠ 0 := by
  have h : ∀ n, 1 ≤ n → (A n : ZMod 3) ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 4 with hlt | hge
      · interval_cases n <;> decide
      · have h3 := A_add_three_zmod (n - 3) (by omega)
        rw [show n - 3 + 3 = n by omega] at h3
        rw [h3]
        exact neg_ne_zero.mpr (ih (n - 3) (by omega) (by omega))
  exact fun h0 => h n hn (by rw [h0]; simp)

theorem x_succ (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  have hA0 : (A n : ℚ) ≠ 0 := by exact_mod_cast A_ne_zero n hn
  unfold x
  rw [A_succ n hn, B_succ n hn]
  push_cast
  field_simp

theorem A_B_eq_cos_sin (n : ℕ) (hn : 1 ≤ n) :
    (A n : ℝ) = (∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2))
        * Real.cos (∑ k ∈ Finset.Icc 1 n, Real.arctan k)
    ∧ (B n : ℝ) = (∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2))
        * Real.sin (∑ k ∈ Finset.Icc 1 n, Real.arctan k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    constructor <;> simp [A, B, gaussProd] <;>
      rw [show (1 : ℝ) + 1 = 2 by norm_num, ← mul_div_assoc,
        Real.mul_self_sqrt (by norm_num)] <;> norm_num
  | succ m hm ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hsum : (∑ k ∈ Finset.Icc 1 (m + 1), Real.arctan k)
        = (∑ k ∈ Finset.Icc 1 m, Real.arctan k) + Real.arctan ((m + 1 : ℕ) : ℝ) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hprod : (∏ k ∈ Finset.Icc 1 (m + 1), Real.sqrt (1 + (k : ℝ) ^ 2))
        = (∏ k ∈ Finset.Icc 1 m, Real.sqrt (1 + (k : ℝ) ^ 2))
          * Real.sqrt (1 + ((m + 1 : ℕ) : ℝ) ^ 2) :=
      Finset.prod_Icc_succ_top (by omega) _
    constructor
    · rw [A_succ m hm, hsum, hprod, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
      push_cast
      rw [ihA, ihB]
      field_simp
    · rw [B_succ m hm, hsum, hprod, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
      push_cast
      rw [ihA, ihB]
      field_simp

theorem x_eq_tan_sum_arctan (n : ℕ) (hn : 1 ≤ n) :
    (x n : ℝ) = Real.tan (∑ k ∈ Finset.Icc 1 n, Real.arctan k) := by
  obtain ⟨hA, hB⟩ := A_B_eq_cos_sin n hn
  have hA0 : (A n : ℝ) ≠ 0 := by exact_mod_cast A_ne_zero n hn
  have hR : (0 : ℝ) < ∏ k ∈ Finset.Icc 1 n, Real.sqrt (1 + (k : ℝ) ^ 2) := by
    apply Finset.prod_pos
    intro k _
    positivity
  have hcos : Real.cos (∑ k ∈ Finset.Icc 1 n, Real.arctan k) ≠ 0 := by
    intro hc
    apply hA0
    rw [hA, hc, mul_zero]
  unfold x
  rw [Real.tan_eq_sin_div_cos]
  push_cast
  rw [hA, hB]
  field_simp

end Arxiv.«2607.05739»

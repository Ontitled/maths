import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination

namespace Maths.OEIS.A000139

/-- Binary digit sum. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- No two consecutive binary digits of `n` are both `1`. -/
def NoAdj (n : ℕ) : Prop :=
  ∀ i, ¬(n.testBit i = true ∧ n.testBit (i + 1) = true)

/-- `n` is an odd Fibbinary number (OEIS A022341): odd, with no two consecutive
binary `1`s. -/
def IsOddFibbinary (n : ℕ) : Prop := Odd n ∧ NoAdj n

lemma s2_zero : s2 0 = 0 := by simp [s2]

lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [s2]
  · unfold s2
    rw [Nat.digits_base_mul (by norm_num) (Nat.pos_of_ne_zero hn)]
    simp

lemma s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = s2 n + 1 := by
  unfold s2
  rw [show 2 * n + 1 = 1 + 2 * n from by ring,
    Nat.digits_add 2 (by norm_num) 1 n (by norm_num) (Or.inl one_ne_zero)]
  simp [add_comm]

lemma s2_succ_le (n : ℕ) : s2 (n + 1) ≤ s2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [s2_two_mul_add_one, s2_two_mul]
    · have hm : m < 2 * m + 1 := by omega
      have h1 : s2 (2 * m + 1 + 1) = s2 (m + 1) := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) from by ring, s2_two_mul]
      rw [h1, s2_two_mul_add_one]
      have := ih m hm
      omega

lemma s2_bounds (n : ℕ) :
    s2 (3 * n) ≤ 2 * s2 n ∧ s2 (3 * n + 2) ≤ s2 n + s2 (n + 1) ∧
      s2 (3 * n + 1) ≤ 2 * s2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases eq_or_ne m 0 with rfl | hm
      · norm_num [s2]
      obtain ⟨hA, hB, hC⟩ := ih m (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (2 * m) = 2 * (3 * m) from by ring, s2_two_mul, s2_two_mul]
        exact hA
      · rw [show 3 * (2 * m) + 2 = 2 * (3 * m + 1) from by ring, s2_two_mul,
          s2_two_mul, s2_two_mul_add_one]
        omega
      · rw [show 3 * (2 * m) + 1 = 2 * (3 * m) + 1 from by ring, s2_two_mul_add_one,
          s2_two_mul]
        omega
    · obtain ⟨hA, hB, hC⟩ := ih m (by omega)
      have hsucc := s2_succ_le m
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (2 * m + 1) = 2 * (3 * m + 1) + 1 from by ring,
          s2_two_mul_add_one, s2_two_mul_add_one]
        omega
      · rw [show 3 * (2 * m + 1) + 2 = 2 * (3 * m + 2) + 1 from by ring,
          s2_two_mul_add_one, s2_two_mul_add_one,
          show 2 * m + 1 + 1 = 2 * (m + 1) from by ring, s2_two_mul]
        omega
      · rw [show 3 * (2 * m + 1) + 1 = 2 * (3 * m + 2) from by ring, s2_two_mul,
          s2_two_mul_add_one]
        omega

lemma testBit_two_mul_zero (m : ℕ) : (2 * m).testBit 0 = false := by
  show (Nat.bit false m).testBit 0 = false
  rw [Nat.testBit_bit_zero]

lemma testBit_two_mul_succ (m i : ℕ) : (2 * m).testBit (i + 1) = m.testBit i := by
  show (Nat.bit false m).testBit (i + 1) = m.testBit i
  rw [Nat.testBit_bit_succ]

lemma testBit_two_mul_add_one_zero (m : ℕ) : (2 * m + 1).testBit 0 = true := by
  show (Nat.bit true m).testBit 0 = true
  rw [Nat.testBit_bit_zero]

lemma testBit_two_mul_add_one_succ (m i : ℕ) :
    (2 * m + 1).testBit (i + 1) = m.testBit i := by
  show (Nat.bit true m).testBit (i + 1) = m.testBit i
  rw [Nat.testBit_bit_succ]

lemma noAdj_two_mul (m : ℕ) : NoAdj (2 * m) ↔ NoAdj m := by
  constructor
  · intro h i hi
    exact h (i + 1) ⟨by rw [testBit_two_mul_succ]; exact hi.1,
      by rw [testBit_two_mul_succ]; exact hi.2⟩
  · intro h i hi
    cases i with
    | zero => rw [testBit_two_mul_zero] at hi; exact absurd hi.1 (by simp)
    | succ i =>
      exact h i ⟨by rw [← testBit_two_mul_succ]; exact hi.1,
        by rw [← testBit_two_mul_succ]; exact hi.2⟩

lemma noAdj_two_mul_add_one (m : ℕ) :
    NoAdj (2 * m + 1) ↔ m.testBit 0 = false ∧ NoAdj m := by
  constructor
  · intro h
    constructor
    · by_contra hb
      rw [Bool.not_eq_false] at hb
      exact h 0 ⟨testBit_two_mul_add_one_zero m, by
        rw [testBit_two_mul_add_one_succ]; exact hb⟩
    · intro i hi
      exact h (i + 1) ⟨by rw [testBit_two_mul_add_one_succ]; exact hi.1,
        by rw [testBit_two_mul_add_one_succ]; exact hi.2⟩
  · rintro ⟨hb, h⟩ i hi
    cases i with
    | zero =>
      rw [testBit_two_mul_add_one_succ, hb] at hi
      exact absurd hi.2 (by simp)
    | succ i =>
      exact h i ⟨by rw [← testBit_two_mul_add_one_succ]; exact hi.1,
        by rw [← testBit_two_mul_add_one_succ]; exact hi.2⟩

lemma even_iff_testBit_zero (m : ℕ) : Even m ↔ m.testBit 0 = false := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · simp [testBit_two_mul_zero]
  · simp [testBit_two_mul_add_one_zero]

/-- The digit-sum characterization: `s2 (3n) = 2 * s2 n` iff `n` has no two
consecutive binary `1`s, and `s2 (3n) = s2 n + s2 (n + 1)` iff `n` is an odd
Fibbinary number. -/
theorem s2_characterization (n : ℕ) :
    (s2 (3 * n) = 2 * s2 n ↔ NoAdj n) ∧
      (s2 (3 * n) = s2 n + s2 (n + 1) ↔ IsOddFibbinary n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · -- n = 2m
      rcases eq_or_ne m 0 with rfl | hm
      · simp [s2, NoAdj, IsOddFibbinary]
      · obtain ⟨ihP, -⟩ := ih m (by omega)
        obtain ⟨hA, -, -⟩ := s2_bounds m
        have h3 : s2 (3 * (2 * m)) = s2 (3 * m) := by
          rw [show 3 * (2 * m) = 2 * (3 * m) from by ring, s2_two_mul]
        constructor
        · rw [h3, s2_two_mul, noAdj_two_mul]
          exact ihP
        · rw [h3, s2_two_mul, s2_two_mul_add_one]
          constructor
          · intro h
            omega
          · rintro ⟨hodd, -⟩
            obtain ⟨k, hk⟩ := hodd
            omega
    · -- n = 2m + 1; split on m
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · -- m = 2k, n = 4k + 1
        obtain ⟨ihP, -⟩ := ih k (by omega)
        have h3 : s2 (3 * (2 * (2 * k) + 1)) = s2 (3 * k) + 2 := by
          rw [show 3 * (2 * (2 * k) + 1) = 2 * (2 * (3 * k) + 1) + 1 from by ring,
            s2_two_mul_add_one, s2_two_mul_add_one]
        have hnoadj : NoAdj (2 * (2 * k) + 1) ↔ NoAdj k := by
          rw [noAdj_two_mul_add_one, noAdj_two_mul]
          simp [testBit_two_mul_zero]
        have hs : s2 (2 * (2 * k) + 1) = s2 k + 1 := by
          rw [s2_two_mul_add_one, s2_two_mul]
        have hs1 : s2 (2 * (2 * k) + 1 + 1) = s2 k + 1 := by
          rw [show 2 * (2 * k) + 1 + 1 = 2 * (2 * k + 1) from by ring, s2_two_mul,
            s2_two_mul_add_one]
        constructor
        · rw [h3, hs, hnoadj]
          constructor
          · intro h
            exact ihP.mp (by omega)
          · intro h
            have := ihP.mpr h
            omega
        · rw [h3, hs, hs1]
          constructor
          · intro h
            exact ⟨⟨2 * k, by ring⟩, hnoadj.mpr (ihP.mp (by omega))⟩
          · rintro ⟨-, hna⟩
            have := ihP.mpr (hnoadj.mp hna)
            omega
      · -- m = 2k + 1, n = 4k + 3: adjacent bits 0 and 1
        obtain ⟨hA, hB, hC⟩ := s2_bounds k
        have hsucc := s2_succ_le k
        have h3 : s2 (3 * (2 * (2 * k + 1) + 1)) = s2 (3 * k + 2) + 1 := by
          rw [show 3 * (2 * (2 * k + 1) + 1) = 2 * (2 * (3 * k + 2)) + 1 from by ring,
            s2_two_mul_add_one, s2_two_mul]
        have hna : ¬NoAdj (2 * (2 * k + 1) + 1) := by
          rw [noAdj_two_mul_add_one]
          simp [testBit_two_mul_add_one_zero]
        constructor
        · rw [h3, s2_two_mul_add_one, s2_two_mul_add_one]
          constructor
          · intro h
            omega
          · intro h
            exact absurd h hna
        · have hs1 : s2 (2 * (2 * k + 1) + 1 + 1) = s2 (k + 1) := by
            rw [show 2 * (2 * k + 1) + 1 + 1 = 2 * (2 * (k + 1)) from by ring,
              s2_two_mul, s2_two_mul]
          rw [h3, s2_two_mul_add_one, s2_two_mul_add_one, hs1]
          constructor
          · intro h
            omega
          · rintro ⟨-, hna'⟩
            exact absurd hna' hna

/-- OEIS A000139: `a(n) = 2 * (3n)! / ((2n + 1)! * (n + 1)!)`. -/
def a139 (n : ℕ) : ℕ :=
  2 * Nat.factorial (3 * n) / (Nat.factorial (2 * n + 1) * Nat.factorial (n + 1))

lemma a139_dvd (n : ℕ) :
    Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) ∣ 2 * Nat.factorial (3 * n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  -- Integrality via `a(n) = 2*C(3n,n) - 8*C(3n,n-1) + C(3n,n+1)`.
  have hC : (3 * n).choose n * Nat.factorial n * Nat.factorial (2 * n) =
      Nat.factorial (3 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 3 * n) (k := n) (by omega)
    rwa [show 3 * n - n = 2 * n from by omega] at h
  have hC1 : (3 * n).choose (n + 1) * Nat.factorial (n + 1) * Nat.factorial (2 * n - 1) =
      Nat.factorial (3 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 3 * n) (k := n + 1) (by omega)
    rwa [show 3 * n - (n + 1) = 2 * n - 1 from by omega] at h
  have hC' : (3 * n).choose (n - 1) * Nat.factorial (n - 1) * Nat.factorial (2 * n + 1) =
      Nat.factorial (3 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 3 * n) (k := n - 1) (by omega)
    rwa [show 3 * n - (n - 1) = 2 * n + 1 from by omega] at h
  have e1 : (Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) : ℤ) * (3 * n).choose n =
      (2 * n + 1) * (n + 1) * Nat.factorial (3 * n) := by
    have hf1 : Nat.factorial (2 * n + 1) = (2 * n + 1) * Nat.factorial (2 * n) :=
      Nat.factorial_succ _
    have hf2 : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
      Nat.factorial_succ _
    have hC' : ((3 * n).choose n : ℤ) * Nat.factorial n * Nat.factorial (2 * n) =
        Nat.factorial (3 * n) := by exact_mod_cast hC
    rw [hf1, hf2]
    push_cast
    linear_combination (2 * n + 1) * (n + 1) * hC'
  have e2 : (Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) : ℤ) * (3 * n).choose (n + 1) =
      (2 * n + 1) * (2 * n) * Nat.factorial (3 * n) := by
    have hf1 : Nat.factorial (2 * n + 1) = (2 * n + 1) * (2 * n) * Nat.factorial (2 * n - 1) := by
      have h2n : Nat.factorial (2 * n) = (2 * n) * Nat.factorial (2 * n - 1) := by
        conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 from by omega]
        rw [Nat.factorial_succ, show (2 * n - 1) + 1 = 2 * n from by omega]
      rw [Nat.factorial_succ, h2n]
      ring
    have hC1' : ((3 * n).choose (n + 1) : ℤ) * Nat.factorial (n + 1) *
        Nat.factorial (2 * n - 1) = Nat.factorial (3 * n) := by exact_mod_cast hC1
    rw [hf1]
    push_cast
    linear_combination (2 * n + 1) * (2 * n) * hC1'
  have e3 : (Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) : ℤ) * (3 * n).choose (n - 1) =
      n * (n + 1) * Nat.factorial (3 * n) := by
    have hf2 : Nat.factorial (n + 1) = (n + 1) * n * Nat.factorial (n - 1) := by
      have hn' : Nat.factorial n = n * Nat.factorial (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 from by omega]
        rw [Nat.factorial_succ, show (n - 1) + 1 = n from by omega]
      rw [Nat.factorial_succ, hn']
      ring
    have hC'' : ((3 * n).choose (n - 1) : ℤ) * Nat.factorial (n - 1) *
        Nat.factorial (2 * n + 1) = Nat.factorial (3 * n) := by exact_mod_cast hC'
    rw [hf2]
    push_cast
    linear_combination n * (n + 1) * hC''
  have key : (Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) : ℤ) *
        (2 * (3 * n).choose n + (3 * n).choose (n + 1) - 8 * (3 * n).choose (n - 1)) =
      2 * Nat.factorial (3 * n) := by
    linear_combination 2 * e1 + e2 - 8 * e3
  have hdvd : (Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) : ℤ) ∣
      2 * Nat.factorial (3 * n) :=
    ⟨2 * (3 * n).choose n + (3 * n).choose (n + 1) - 8 * (3 * n).choose (n - 1), key.symm⟩
  exact_mod_cast hdvd

lemma a139_mul (n : ℕ) :
    Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) * a139 n =
      2 * Nat.factorial (3 * n) :=
  Nat.mul_div_cancel' (a139_dvd n)

lemma a139_pos (n : ℕ) : 0 < a139 n := by
  rcases Nat.eq_zero_or_pos (a139 n) with h | h
  · have hm := a139_mul n
    rw [h, mul_zero] at hm
    have hpos : 0 < 2 * Nat.factorial (3 * n) := by positivity
    omega
  · exact h

lemma padicValNat_two_factorial (m : ℕ) :
    padicValNat 2 (Nat.factorial m) = m - s2 m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  simpa [s2] using h

lemma padicValNat_a139_eq_zero_iff (n : ℕ) :
    padicValNat 2 (a139 n) = 0 ↔ s2 (3 * n) = s2 n + s2 (n + 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : padicValNat 2 (Nat.factorial (2 * n + 1) * Nat.factorial (n + 1) * a139 n) =
      padicValNat 2 (2 * Nat.factorial (3 * n)) := by
    rw [a139_mul]
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (ne_of_gt (a139_pos n)),
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    padicValNat.mul (by norm_num) (Nat.factorial_ne_zero _), padicValNat_self] at h1
  rw [padicValNat_two_factorial, padicValNat_two_factorial, padicValNat_two_factorial,
    s2_two_mul_add_one] at h1
  have b1 : s2 (3 * n) ≤ 3 * n := Nat.digit_sum_le 2 (3 * n)
  have b2 : s2 (n + 1) ≤ n + 1 := Nat.digit_sum_le 2 (n + 1)
  have b3 : s2 n ≤ n := Nat.digit_sum_le 2 n
  omega

/-- OEIS A000139 conjecture (Peter Bala, 2025), proved: `a(n)` is odd iff `n`
is an odd Fibbinary number (a term of A022341). -/
theorem a139_odd_iff (n : ℕ) : Odd (a139 n) ↔ IsOddFibbinary n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd (a139 n) ↔ padicValNat 2 (a139 n) = 0 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    constructor
    · intro h
      exact padicValNat.eq_zero_of_not_dvd h
    · intro h hdvd
      exact (dvd_iff_padicValNat_ne_zero (ne_of_gt (a139_pos n))).mp hdvd h
  rw [hodd, padicValNat_a139_eq_zero_iff]
  exact (s2_characterization n).2

end Maths.OEIS.A000139

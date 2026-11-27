import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Field

open Real Filter Topology

namespace Batch3

/-- The `n`-th digit (0-indexed) after the radix point in the base-`b`
expansion of `x` (copied from FormalConjecturesForMathlib). -/
noncomputable def digitSeq (b : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(b : ℝ) ^ (n + 1) * Int.fract x⌋₊ % b

noncomputable def IsNormalInBase (b : ℕ) (x : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ j, w j < b) →
    Tendsto
      (fun n : ℕ =>
        (((Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b x (i + j) = w j)).card : ℝ) / n)
      atTop
      (nhds (1 / (b : ℝ) ^ k))

def IsRichInBase (b : ℕ) (x : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℕ), (∀ j, w j < b) → ∃ i, ∀ j : Fin k, digitSeq b x (i + j) = w j

def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

section Digits

variable {b : ℕ} (hb : 2 ≤ b)

lemma fract_pow_mul_fract (i : ℕ) (x : ℝ) :
    Int.fract ((b : ℝ) ^ i * x) = Int.fract ((b : ℝ) ^ i * Int.fract x) := by
  have h : (b : ℝ) ^ i * x = (b : ℝ) ^ i * Int.fract x + ((b ^ i * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [h, Int.fract_add_intCast]

lemma digitSeq_shift (i j : ℕ) (x : ℝ) :
    digitSeq b x (i + j) = digitSeq b ((b : ℝ) ^ i * x) j := by
  unfold digitSeq
  rw [fract_pow_mul_fract]
  set y : ℝ := (b : ℝ) ^ i * Int.fract x with hy
  have hy0 : 0 ≤ y := by positivity
  have hfloor : ⌊(b : ℝ) ^ (i + j + 1) * Int.fract x⌋₊
      = ⌊(b : ℝ) ^ (j + 1) * Int.fract y⌋₊ + b ^ (j + 1) * ⌊y⌋₊ := by
    have h1 : (b : ℝ) ^ (i + j + 1) * Int.fract x
        = (b : ℝ) ^ (j + 1) * Int.fract y + ((b ^ (j + 1) * ⌊y⌋₊ : ℕ) : ℝ) := by
      have hyf : Int.fract y = y - ⌊y⌋₊ := by
        rw [Int.fract, natCast_floor_eq_intCast_floor hy0]
      rw [hyf, hy]
      push_cast
      have hexp : i + j + 1 = i + (j + 1) := by omega
      rw [hexp, pow_add]
      ring
    rw [h1, Nat.floor_add_natCast (by positivity) _]
  rw [hfloor]
  have hmul : b ^ (j + 1) * ⌊y⌋₊ = b * (b ^ j * ⌊y⌋₊) := by rw [pow_succ]; ring
  rw [hmul, Nat.add_mul_mod_self_left]

/-- Value of a digit block `w` of length `k` in base `b`. -/
def blockVal (b k : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, w j * b ^ (k - 1 - j)

lemma blockVal_succ (k : ℕ) (w : ℕ → ℕ) :
    blockVal b (k + 1) w = b * blockVal b k w + w k := by
  unfold blockVal
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have h : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
    rw [h, pow_succ]
    ring
  · simp

lemma floor_pow_succ (hb : 2 ≤ b) (y : ℝ) (k : ℕ) :
    ⌊(b : ℝ) ^ (k + 1) * y⌋₊ = b * ⌊(b : ℝ) ^ k * y⌋₊ + ⌊(b : ℝ) ^ (k + 1) * y⌋₊ % b := by
  conv_lhs => rw [← Nat.div_add_mod ⌊(b : ℝ) ^ (k + 1) * y⌋₊ b]
  congr 1
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h : (b : ℝ) ^ (k + 1) * y / b = (b : ℝ) ^ k * y := by
    field_simp
    rw [pow_succ]
    ring
  rw [← h, Nat.floor_div_natCast]

lemma mul_add_eq_iff (hb : 2 ≤ b) {A B d w : ℕ} (hd : d < b) (hw : w < b) :
    b * A + d = b * B + w ↔ A = B ∧ d = w := by
  have hbpos : 0 < b := by omega
  constructor
  · intro h
    have hmod := congrArg (· % b) h
    rw [add_comm (b * A) d, add_comm (b * B) w, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hw] at hmod
    have hdiv := congrArg (· / b) h
    rw [add_comm (b * A) d, add_comm (b * B) w,
      Nat.add_mul_div_left _ _ hbpos, Nat.add_mul_div_left _ _ hbpos,
      Nat.div_eq_of_lt hd, Nat.div_eq_of_lt hw, zero_add, zero_add] at hdiv
    exact ⟨hdiv, hmod⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma floor_eq_blockVal_iff (hb : 2 ≤ b) {y : ℝ} (_hy0 : 0 ≤ y) (hy1 : y < 1) (k : ℕ) (w : ℕ → ℕ)
    (hw : ∀ j < k, w j < b) :
    ⌊(b : ℝ) ^ k * y⌋₊ = blockVal b k w ↔
      ∀ j < k, ⌊(b : ℝ) ^ (j + 1) * y⌋₊ % b = w j := by
  induction k with
  | zero =>
    simp [blockVal, Nat.floor_eq_zero.2 (by simpa using hy1)]
  | succ k ih =>
    have hwk : ∀ j < k, w j < b := fun j hj => hw j (by omega)
    rw [blockVal_succ, floor_pow_succ hb,
      mul_add_eq_iff hb (Nat.mod_lt _ (by omega : 0 < b)) (hw k (by omega)),
      ih hwk]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (by omega), h k (by omega)⟩

lemma blockVal_lt_pow (hb : 2 ≤ b) (k : ℕ) (w : ℕ → ℕ) (hw : ∀ j < k, w j < b) :
    blockVal b k w < b ^ k := by
  induction k with
  | zero => simp [blockVal]
  | succ k ih =>
    rw [blockVal_succ]
    have hV : blockVal b k w ≤ b ^ k - 1 := by
      have := ih (fun j hj => hw j (by omega))
      omega
    have hwk : w k ≤ b - 1 := by
      have := hw k (by omega)
      omega
    have hbpos : 0 < b := by omega
    calc b * blockVal b k w + w k ≤ b * (b ^ k - 1) + (b - 1) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left b hV) hwk
      _ = b ^ (k + 1) - 1 := by
          rw [pow_succ']
          have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b hbpos
          have h2 : b * (b ^ k - 1) = b * b ^ k - b := by rw [Nat.mul_sub, mul_one]
          have h3 : b * 1 ≤ b * b ^ k := Nat.mul_le_mul_left b h1
          omega
      _ < b ^ (k + 1) := by
          have h1 : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b hbpos
          omega

/-- Base-`b` digits of `m` as a block of length `k`. -/
def digitsOf (b k m : ℕ) : ℕ → ℕ := fun j => (m / b ^ (k - 1 - j)) % b

lemma digitsOf_lt (hb : 2 ≤ b) (k m j : ℕ) : digitsOf b k m j < b :=
  Nat.mod_lt _ (by omega)

lemma blockVal_digitsOf (hb : 2 ≤ b) (k m : ℕ) (hm : m < b ^ k) :
    blockVal b k (digitsOf b k m) = m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    simp [blockVal, hm]
  | succ k ih =>
    rw [blockVal_succ]
    have hbpos : 0 < b := by omega
    have hdiv : m / b < b ^ k := by
      rw [pow_succ] at hm
      exact (Nat.div_lt_iff_lt_mul hbpos).2 hm
    have hsum : blockVal b k (digitsOf b (k + 1) m) = blockVal b k (digitsOf b k (m / b)) := by
      unfold blockVal
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      unfold digitsOf
      have h1 : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      have h2 : m / b ^ (k + 1 - 1 - j) = (m / b) / b ^ (k - 1 - j) := by
        rw [h1, pow_succ, Nat.div_div_eq_div_mul, mul_comm]
      rw [h2]
    rw [hsum, ih (m / b) hdiv]
    have hlast : digitsOf b (k + 1) m k = m % b := by
      unfold digitsOf
      simp
    rw [hlast, Nat.div_add_mod]

lemma block_occurs_iff (hb : 2 ≤ b) (k i : ℕ) (x : ℝ) (w : ℕ → ℕ)
    (hw : ∀ j < k, w j < b) :
    (∀ j < k, digitSeq b x (i + j) = w j) ↔
      Int.fract ((b : ℝ) ^ i * x) ∈
        Set.Ico ((blockVal b k w : ℝ) / (b : ℝ) ^ k)
          (((blockVal b k w : ℝ) + 1) / (b : ℝ) ^ k) := by
  have hbpos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hdig : ∀ j : ℕ, digitSeq b x (i + j)
      = ⌊(b : ℝ) ^ (j + 1) * Int.fract ((b : ℝ) ^ i * x)⌋₊ % b := by
    intro j
    rw [digitSeq_shift]
    rfl
  rw [Set.mem_Ico]
  constructor
  · intro h
    have hfloor : ⌊(b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * x)⌋₊ = blockVal b k w :=
      (floor_eq_blockVal_iff hb (Int.fract_nonneg _) (Int.fract_lt_one _) k w hw).2
        (fun j hj => by rw [← hdig j]; exact h j hj)
    have hle := (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ (b:ℝ)^k * Int.fract ((b:ℝ)^i * x))).1 hfloor
    constructor
    · rw [div_le_iff₀ hbpos, mul_comm]
      exact hle.1
    · rw [lt_div_iff₀ hbpos, mul_comm]
      have := hle.2
      linarith
  · intro h j hj
    have hfloor : ⌊(b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * x)⌋₊ = blockVal b k w := by
      rw [Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ (b:ℝ)^k * Int.fract ((b:ℝ)^i * x))]
      constructor
      · have := (div_le_iff₀ hbpos).1 h.1
        rwa [mul_comm] at this
      · have := (lt_div_iff₀ hbpos).1 h.2
        rw [mul_comm] at this
        linarith
    have := (floor_eq_blockVal_iff hb (Int.fract_nonneg _) (Int.fract_lt_one _) k w hw).1 hfloor j hj
    rw [← hdig j] at this
    exact this


end Digits

section RichDense

variable {b : ℕ} (hb : 2 ≤ b)

lemma coe_fract_addCircle (q : ℝ) : ((Int.fract q : ℝ) : AddCircle (1 : ℝ)) = (q : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq]
  exact ⟨⌊q⌋, by simp [← Int.self_sub_floor]⟩

lemma rich_dense (hb : 2 ≤ b) (ξ : ℝ) (h : IsRichInBase b ξ) :
    Dense (Set.range fun n => (((b : ℝ) ^ n * ξ : ℝ) : AddCircle (1 : ℝ))) := by
  intro p
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective p
  set ε' := min ε (1 / 2) with hε'def
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ε'⁻¹) hb1
  have hbk : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hlen : (1 : ℝ) / (b : ℝ) ^ k < ε' := by
    rw [one_div_lt hbk hε'0]
    rwa [one_div]
  obtain ⟨i, hi⟩ := h k (fun j : Fin k => digitSeq b q j.val)
    (fun j => Nat.mod_lt _ (by omega : 0 < b))
  have hocc : ∀ j < k, digitSeq b ξ (i + j) = digitSeq b q j := fun j hj => hi ⟨j, hj⟩
  have hw : ∀ j < k, digitSeq b q j < b := fun j _ => Nat.mod_lt _ (by omega : 0 < b)
  have hmem := (block_occurs_iff hb k i ξ (digitSeq b q) hw).1 hocc
  have hfloorq : ⌊(b : ℝ) ^ k * Int.fract q⌋₊ = blockVal b k (digitSeq b q) :=
    (floor_eq_blockVal_iff hb (Int.fract_nonneg _) (Int.fract_lt_one _) k (digitSeq b q) hw).2
      (fun j _ => rfl)
  have htmem : Int.fract q ∈ Set.Ico ((blockVal b k (digitSeq b q) : ℝ) / (b : ℝ) ^ k)
      (((blockVal b k (digitSeq b q) : ℝ) + 1) / (b : ℝ) ^ k) := by
    rw [Set.mem_Ico]
    have hle := (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ (b:ℝ)^k * Int.fract q)).1 hfloorq
    constructor
    · rw [div_le_iff₀ hbk, mul_comm]; exact hle.1
    · rw [lt_div_iff₀ hbk, mul_comm]
      have := hle.2
      linarith
  have hdiff : |Int.fract ((b : ℝ) ^ i * ξ) - Int.fract q| < ε' := by
    have h1 : Int.fract ((b : ℝ) ^ i * ξ) - Int.fract q < (1 : ℝ) / (b : ℝ) ^ k := by
      have ha := hmem.2
      have ht := htmem.1
      rw [lt_div_iff₀ hbk] at ha
      rw [div_le_iff₀ hbk] at ht
      have hlen2 : ((blockVal b k (digitSeq b q) : ℝ) + 1) - blockVal b k (digitSeq b q) = 1 := by ring
      have : Int.fract ((b : ℝ) ^ i * ξ) * (b : ℝ) ^ k - Int.fract q * (b : ℝ) ^ k < 1 := by
        linarith
      have hsub : (Int.fract ((b : ℝ) ^ i * ξ) - Int.fract q) * (b : ℝ) ^ k < 1 := by
        rw [sub_mul]; exact this
      rw [lt_div_iff₀ hbk]
      exact hsub
    have h2 : Int.fract q - Int.fract ((b : ℝ) ^ i * ξ) < (1 : ℝ) / (b : ℝ) ^ k := by
      have ha := hmem.1
      have ht := htmem.2
      rw [div_le_iff₀ hbk] at ha
      rw [lt_div_iff₀ hbk] at ht
      have : Int.fract q * (b : ℝ) ^ k - Int.fract ((b : ℝ) ^ i * ξ) * (b : ℝ) ^ k < 1 := by
        linarith
      have hsub : (Int.fract q - Int.fract ((b : ℝ) ^ i * ξ)) * (b : ℝ) ^ k < 1 := by
        rw [sub_mul]; exact this
      rw [lt_div_iff₀ hbk]
      exact hsub
    rw [abs_lt]
    constructor <;> linarith [hlen]
  refine ⟨((b : ℝ) ^ i * ξ : AddCircle (1 : ℝ)), ⟨i, rfl⟩, ?_⟩
  have hdist : dist (q : AddCircle (1 : ℝ)) (((b : ℝ) ^ i * ξ : ℝ) : AddCircle (1 : ℝ))
      = |Int.fract ((b : ℝ) ^ i * ξ) - Int.fract q| := by
    rw [← coe_fract_addCircle q, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have hcoe : (((Int.fract q - (b : ℝ) ^ i * ξ : ℝ)) : AddCircle (1 : ℝ))
        = ((Int.fract q - Int.fract ((b : ℝ) ^ i * ξ) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      refine ⟨⌊(b : ℝ) ^ i * ξ⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.fract]
      ring
    rw [hcoe]
    have hle : |Int.fract q - Int.fract ((b : ℝ) ^ i * ξ)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_sub_comm]
      simpa using hdiff.le.trans (min_le_right _ _)
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).2 hle, abs_sub_comm]
  rw [hdist]
  exact hdiff.trans_le (min_le_left _ _)

lemma dense_rich (hb : 2 ≤ b) (ξ : ℝ)
    (h : Dense (Set.range fun n => (((b : ℝ) ^ n * ξ : ℝ) : AddCircle (1 : ℝ)))) :
    IsRichInBase b ξ := by
  intro k w hw
  set wN : ℕ → ℕ := fun j => if hj : j < k then w ⟨j, hj⟩ else 0 with hwNdef
  have hwN : ∀ j < k, wN j < b := by
    intro j hj
    rw [hwNdef]
    simp only [dif_pos hj]
    exact hw ⟨j, hj⟩
  set m := blockVal b k wN with hmdef
  have hm : m < b ^ k := blockVal_lt_pow hb k wN hwN
  have hbkr : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  set t : ℝ := ((m : ℝ) + 1 / 2) / (b : ℝ) ^ k with htdef
  set ε : ℝ := 1 / (2 * (b : ℝ) ^ k) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨y, ⟨i, rfl⟩, hdist⟩ := (Metric.mem_closure_iff.1 (h (t : AddCircle (1 : ℝ)))) ε hε
  have hnorm : |t - (b : ℝ) ^ i * ξ - round (t - (b : ℝ) ^ i * ξ)| < ε := by
    have hd : dist (t : AddCircle (1 : ℝ)) (((b : ℝ) ^ i * ξ : ℝ) : AddCircle (1 : ℝ))
        = ‖((t - (b : ℝ) ^ i * ξ : ℝ) : AddCircle (1 : ℝ))‖ := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    rw [hd, AddCircle.norm_eq] at hdist
    simpa using hdist
  set z : ℝ := t - (b : ℝ) ^ i * ξ - round (t - (b : ℝ) ^ i * ξ) with hzdef
  have h2 : t - z ∈ Set.Ioo ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) := by
    rw [Set.mem_Ioo]
    have hzabs : |z| < ε := hnorm
    rw [abs_lt] at hzabs
    have hz1 : z < 1 / (2 * (b : ℝ) ^ k) := by rw [← hεdef]; exact hzabs.2
    have hz2 : -(1 / (2 * (b : ℝ) ^ k)) < z := by rw [← hεdef]; exact hzabs.1
    have e1 : (m : ℝ) / (b : ℝ) ^ k = t - 1 / (2 * (b : ℝ) ^ k) := by
      rw [htdef]
      field_simp
      ring
    have e2 : ((m : ℝ) + 1) / (b : ℝ) ^ k = t + 1 / (2 * (b : ℝ) ^ k) := by
      rw [htdef]
      field_simp
      ring
    constructor <;> linarith
  have hfract : Int.fract ((b : ℝ) ^ i * ξ) = t - z := by
    have h1 : (b : ℝ) ^ i * ξ = (t - z) + (-round (t - (b : ℝ) ^ i * ξ) : ℤ) := by
      rw [hzdef]
      push_cast
      ring
    have h3 : t - z ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · exact (div_nonneg (by positivity) hbkr.le).trans h2.1.le
      · have hle : ((m : ℝ) + 1) / (b : ℝ) ^ k ≤ 1 := by
          rw [div_le_one hbkr]
          have : m + 1 ≤ b ^ k := hm
          exact_mod_cast this
        exact h2.2.trans_le hle
    rw [h1, Int.fract_add_intCast, Int.fract_eq_self.2 h3]
  have hmem : Int.fract ((b : ℝ) ^ i * ξ) ∈
      Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) := by
    rw [hfract]
    exact ⟨h2.1.le, h2.2⟩
  have hocc := (block_occurs_iff hb k i ξ wN hwN).2 hmem
  refine ⟨i, fun j => ?_⟩
  have hj := hocc j.val j.isLt
  rw [hwNdef] at hj
  simpa using hj

theorem isRichInBase_iff_dense (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) :
    IsRichInBase b ξ ↔ Dense (Set.range fun n => (↑((b : ℝ) ^ n * ξ) : AddCircle (1 : ℝ))) :=
  ⟨rich_dense hb ξ, dense_rich hb ξ⟩

end RichDense


section Normal

variable {b : ℕ} (hb : 2 ≤ b)

lemma floor_eq_iff_mem_Ico (hb : 2 ≤ b) {y : ℝ} (hy0 : 0 ≤ y) (_hy1 : y < 1) (k m : ℕ) :
    ⌊(b : ℝ) ^ k * y⌋₊ = m ↔
      y ∈ Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) := by
  have hbpos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  rw [Set.mem_Ico, Nat.floor_eq_iff (mul_nonneg hbpos.le hy0)]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ hbpos, mul_comm]; exact h1
    · rw [lt_div_iff₀ hbpos, mul_comm]
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have := (div_le_iff₀ hbpos).1 h1
      rwa [mul_comm] at this
    · have := (lt_div_iff₀ hbpos).1 h2
      rw [mul_comm] at this
      linarith

lemma equidistributed_normal (hb : 2 ≤ b) (ξ : ℝ)
    (h : IsEquidistributedModuloOne fun n => (b : ℝ) ^ n * ξ) : IsNormalInBase b ξ := by
  intro k w hw
  set wN : ℕ → ℕ := fun j => if hj : j < k then w ⟨j, hj⟩ else 0 with hwNdef
  have hwN : ∀ j < k, wN j < b := by
    intro j hj
    rw [hwNdef]
    simp only [dif_pos hj]
    exact hw ⟨j, hj⟩
  set m := blockVal b k wN with hmdef
  have hm : m < b ^ k := blockVal_lt_pow hb k wN hwN
  have hbkr : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hfilter : ∀ n : ℕ,
      ((Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b ξ (i + j) = w j)).card
        = ((Finset.range n).filter
            (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
              Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k))).card := by
    intro n
    congr 1
    apply Finset.filter_congr
    intro i _
    constructor
    · intro hi
      exact (block_occurs_iff hb k i ξ wN hwN).1 (fun j hj => by
        have := hi ⟨j, hj⟩
        rw [hwNdef]
        simp only [dif_pos hj]
        exact this)
    · intro hi j
      have := (block_occurs_iff hb k i ξ wN hwN).2 hi j.val j.isLt
      rw [hwNdef] at this
      simpa using this
  have hIcc : Tendsto (fun n : ℕ =>
      (((Finset.range n).filter
        (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
          Set.Icc ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k))).card : ℝ) / n)
      atTop (nhds (1 / (b : ℝ) ^ k)) := by
    have hsub : Set.Icc ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) ⊆ Set.Icc 0 1 := by
      apply Set.Icc_subset_Icc
      · positivity
      · rw [div_le_one hbkr]
        have : m + 1 ≤ b ^ k := hm
        exact_mod_cast this
    have hle : (m : ℝ) / (b : ℝ) ^ k ≤ ((m : ℝ) + 1) / (b : ℝ) ^ k := by
      apply div_le_div_of_nonneg_right _ hbkr.le
      linarith
    have := h ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) hle hsub
    have hlim : (((m : ℝ) + 1) / (b : ℝ) ^ k - (m : ℝ) / (b : ℝ) ^ k) / (1 - 0)
        = 1 / (b : ℝ) ^ k := by
      rw [div_sub_div_same]
      ring
    rwa [hlim] at this
  have heq : Tendsto (fun n : ℕ =>
      (((Finset.range n).filter
        (fun i => Int.fract ((b : ℝ) ^ i * ξ) = ((m : ℝ) + 1) / (b : ℝ) ^ k)).card : ℝ) / n)
      atTop (nhds 0) := by
    have hsub : Set.Icc (((m : ℝ) + 1) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) ⊆ Set.Icc 0 1 := by
      apply Set.Icc_subset_Icc
      · positivity
      · rw [div_le_one hbkr]
        have : m + 1 ≤ b ^ k := hm
        exact_mod_cast this
    have := h (((m : ℝ) + 1) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) le_rfl hsub
    have hlim : ((((m : ℝ) + 1) / (b : ℝ) ^ k) - (((m : ℝ) + 1) / (b : ℝ) ^ k)) / (1 - 0) = 0 := by
      simp
    rw [hlim] at this
    apply this.congr
    intro n
    have hfeq : (Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
            Set.Icc (((m : ℝ) + 1) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k))
        = (Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) = ((m : ℝ) + 1) / (b : ℝ) ^ k) := by
      apply Finset.filter_congr
      intro i _
      simp
    rw [hfeq]
  have hcard : ∀ n : ℕ,
      (((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
            Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k))).card : ℝ)
        = (((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
            Set.Icc ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k))).card : ℝ)
          - (((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) = ((m : ℝ) + 1) / (b : ℝ) ^ k)).card : ℝ) := by
    intro n
    have hset : (Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
            Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k))
        = ((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
            Set.Icc ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k)))
          \ ((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) = ((m : ℝ) + 1) / (b : ℝ) ^ k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Set.mem_Ico, Set.mem_Icc]
      constructor
      · rintro ⟨hi, h1, h2⟩
        exact ⟨⟨hi, h1, h2.le⟩, fun h3 => (ne_of_lt h2) h3.2⟩
      · rintro ⟨⟨hi, h1, h2⟩, h3⟩
        exact ⟨hi, h1, lt_of_le_of_ne h2 (fun h4 => h3 ⟨hi, h4⟩)⟩
    have hsub : (Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) = ((m : ℝ) + 1) / (b : ℝ) ^ k)
        ⊆ (Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈
            Set.Icc ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k)) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rw [hi.2, Set.mem_Icc]
      constructor
      · apply div_le_div_of_nonneg_right _ hbkr.le
        linarith
      · exact le_rfl
    rw [hset, Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
    exact Nat.cast_sub (Finset.card_le_card hsub)
  apply Tendsto.congr (fun n => by rw [hfilter n, hcard n, sub_div])
  have := hIcc.sub heq
  simpa using this

lemma normal_equidistributed (hb : 2 ≤ b) (ξ : ℝ) (h : IsNormalInBase b ξ) :
    IsEquidistributedModuloOne fun n => (b : ℝ) ^ n * ξ := by
  intro c d hcd hsub
  have hc0 : 0 ≤ c := (hsub (Set.left_mem_Icc.2 hcd)).1
  have hd1 : d ≤ 1 := (hsub (Set.right_mem_Icc.2 hcd)).2
  simp only [sub_zero, div_one]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (4 / ε) 1) hb1
  have hbk : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have h4 : 4 < ε * (b : ℝ) ^ k := by
    have h1 : 4 / ε < (b : ℝ) ^ k := lt_of_le_of_lt (le_max_left _ _) hk
    have h2 := (div_lt_iff₀ hε).1 h1
    linarith [h2]
  have h2k : 2 / (b : ℝ) ^ k < ε / 2 := by
    rw [div_lt_iff₀ hbk]
    linarith
  set f : ℕ → ℕ := fun i => ⌊(b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * ξ)⌋₊ with hfdef
  have hf_lt : ∀ i, f i < b ^ k := by
    intro i
    rw [hfdef]
    simp only []
    rw [Nat.floor_lt (mul_nonneg hbk.le (Int.fract_nonneg _))]
    have := Int.fract_lt_one ((b : ℝ) ^ i * ξ)
    have h3 : (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * ξ) < (b : ℝ) ^ k * 1 :=
      mul_lt_mul_of_pos_left this hbk
    simpa using h3
  have hblock : ∀ m < b ^ k, Tendsto
      (fun n : ℕ => (((Finset.range n).filter (fun i => f i = m)).card : ℝ) / n)
      atTop (nhds (1 / (b : ℝ) ^ k)) := by
    intro m hm
    have hnorm := h k (fun j : Fin k => digitsOf b k m j.val)
      (fun j => digitsOf_lt hb k m j.val)
    apply hnorm.congr
    intro n
    have hfeq : (Finset.range n).filter
          (fun i => ∀ j : Fin k, digitSeq b ξ (i + j) = digitsOf b k m j.val)
        = (Finset.range n).filter (fun i => f i = m) := by
      apply Finset.filter_congr
      intro i _
      refine ⟨fun hi => ?_, fun hi j => ?_⟩
      · have hocc : ∀ j < k, digitSeq b ξ (i + j) = digitsOf b k m j :=
          fun j hj => hi ⟨j, hj⟩
        have hmem := (block_occurs_iff hb k i ξ (digitsOf b k m)
          (fun j _ => digitsOf_lt hb k m j)).1 hocc
        rw [blockVal_digitsOf hb k m hm] at hmem
        exact (floor_eq_iff_mem_Ico hb (Int.fract_nonneg _) (Int.fract_lt_one _) k m).2 hmem
      · have hmem : Int.fract ((b : ℝ) ^ i * ξ) ∈
            Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) :=
          (floor_eq_iff_mem_Ico hb (Int.fract_nonneg _) (Int.fract_lt_one _) k m).1 hi
        rw [← blockVal_digitsOf hb k m hm] at hmem
        exact (block_occurs_iff hb k i ξ (digitsOf b k m)
          (fun j _ => digitsOf_lt hb k m j)).2 hmem j.val j.isLt
    rw [hfeq]
  set Aminus : Finset ℕ := Finset.Ico ⌈c * (b : ℝ) ^ k⌉₊ ⌊d * (b : ℝ) ^ k⌋₊ with hAminusdef
  set Aplus : Finset ℕ := (Finset.range (b ^ k)).filter
    (fun m => (m : ℝ) ≤ d * (b : ℝ) ^ k ∧ c * (b : ℝ) ^ k < (m : ℝ) + 1) with hAplusdef
  have hAminus_lt : ∀ m ∈ Aminus, m < b ^ k := by
    intro m hm
    rw [hAminusdef, Finset.mem_Ico] at hm
    have h1 : ⌊d * (b : ℝ) ^ k⌋₊ ≤ b ^ k := by
      apply Nat.floor_le_of_le
      have h2 : d * (b : ℝ) ^ k ≤ 1 * (b : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hd1 hbk.le
      simpa using h2
    exact lt_of_lt_of_le hm.2 h1
  have hAminus_card : (d - c) * (b : ℝ) ^ k - 2 ≤ (Aminus.card : ℝ) := by
    have hcard : Aminus.card = ⌊d * (b : ℝ) ^ k⌋₊ - ⌈c * (b : ℝ) ^ k⌉₊ := by
      rw [hAminusdef, Nat.card_Ico]
    have hge : ⌊d * (b : ℝ) ^ k⌋₊ ≤ Aminus.card + ⌈c * (b : ℝ) ^ k⌉₊ := by
      rw [hcard]; omega
    have h1 : d * (b : ℝ) ^ k < ⌊d * (b : ℝ) ^ k⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌈c * (b : ℝ) ^ k⌉₊ < c * (b : ℝ) ^ k + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hc0 hbk.le)
    have hge' : (⌊d * (b : ℝ) ^ k⌋₊ : ℝ) ≤ (Aminus.card : ℝ) + ⌈c * (b : ℝ) ^ k⌉₊ := by
      exact_mod_cast hge
    push_cast at h1 h2 ⊢
    linarith
  have hAplus_card : (Aplus.card : ℝ) ≤ (d - c) * (b : ℝ) ^ k + 2 := by
    have hsubA : Aplus ⊆ Finset.Icc ⌊c * (b : ℝ) ^ k⌋₊ ⌊d * (b : ℝ) ^ k⌋₊ := by
      intro m hm
      rw [hAplusdef, Finset.mem_filter] at hm
      rw [Finset.mem_Icc]
      constructor
      · have hlt : ⌊c * (b : ℝ) ^ k⌋₊ < m + 1 := by
          rw [Nat.floor_lt (mul_nonneg hc0 hbk.le)]
          have := hm.2.2
          push_cast at this ⊢
          linarith
        omega
      · exact (Nat.le_floor_iff (mul_nonneg (hc0.trans hcd) hbk.le)).2 hm.2.1
    have hcardle : Aplus.card ≤ ⌊d * (b : ℝ) ^ k⌋₊ + 1 - ⌊c * (b : ℝ) ^ k⌋₊ := by
      have := Finset.card_le_card hsubA
      rwa [Nat.card_Icc] at this
    have hle : ⌊c * (b : ℝ) ^ k⌋₊ ≤ ⌊d * (b : ℝ) ^ k⌋₊ + 1 := by
      have hmono : ⌊c * (b : ℝ) ^ k⌋₊ ≤ ⌊d * (b : ℝ) ^ k⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hcd hbk.le)
      omega
    have h1 : (⌊d * (b : ℝ) ^ k⌋₊ : ℝ) ≤ d * (b : ℝ) ^ k :=
      Nat.floor_le (mul_nonneg (hc0.trans hcd) hbk.le)
    have h2 : c * (b : ℝ) ^ k < ⌊c * (b : ℝ) ^ k⌋₊ + 1 := Nat.lt_floor_add_one _
    have hcardle' : (Aplus.card : ℝ) ≤ (⌊d * (b : ℝ) ^ k⌋₊ : ℝ) + 1 - ⌊c * (b : ℝ) ^ k⌋₊ := by
      have h3 : (Aplus.card : ℝ) ≤ ((⌊d * (b : ℝ) ^ k⌋₊ + 1 - ⌊c * (b : ℝ) ^ k⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hcardle
      rw [Nat.cast_sub hle] at h3
      push_cast at h3
      exact h3
    push_cast at h1 h2 ⊢
    linarith
  have hsum : ∀ (A : Finset ℕ) (n : ℕ),
      ∑ m ∈ A, ((Finset.range n).filter (fun i => f i = m)).card
        = ((Finset.range n).filter (fun i => f i ∈ A)).card := by
    intro A n
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.range n).filter (fun i => f i ∈ A)) (t := A) (f := f)
      (by intro i hi; exact (Finset.mem_filter.1 hi).2)
    rw [h]
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro i _
    constructor
    · intro h; exact ⟨by rw [h]; exact hm, h⟩
    · intro h; exact h.2
  have hlo : ∀ n : ℕ, ((Finset.range n).filter (fun i => f i ∈ Aminus)).card
      ≤ ((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈ Set.Icc c d)).card := by
    intro n
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hm := hi.2
    rw [hAminusdef, Finset.mem_Ico] at hm
    have hmem : Int.fract ((b : ℝ) ^ i * ξ) ∈
        Set.Ico ((f i : ℝ) / (b : ℝ) ^ k) (((f i : ℝ) + 1) / (b : ℝ) ^ k) :=
      (floor_eq_iff_mem_Ico hb (Int.fract_nonneg _) (Int.fract_lt_one _) k (f i)).1 rfl
    rw [Set.mem_Icc]
    constructor
    · have h1 : c * (b : ℝ) ^ k ≤ (f i : ℝ) := by
        have := (Nat.ceil_le.1 hm.1)
        exact_mod_cast this
      have h2 : c ≤ (f i : ℝ) / (b : ℝ) ^ k := by
        rw [le_div_iff₀ hbk]
        linarith [h1]
      exact h2.trans hmem.1
    · have h1 : ((f i : ℝ) + 1) / (b : ℝ) ^ k ≤ d := by
        rw [div_le_iff₀ hbk]
        have h2 : (f i : ℝ) + 1 ≤ ⌊d * (b : ℝ) ^ k⌋₊ := by
          have : f i + 1 ≤ ⌊d * (b : ℝ) ^ k⌋₊ := hm.2
          exact_mod_cast this
        have h3 : (⌊d * (b : ℝ) ^ k⌋₊ : ℝ) ≤ d * (b : ℝ) ^ k :=
          Nat.floor_le (mul_nonneg (hc0.trans hcd) hbk.le)
        linarith
      exact hmem.2.le.trans h1
  have hhi : ∀ n : ℕ, ((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈ Set.Icc c d)).card
      ≤ ((Finset.range n).filter (fun i => f i ∈ Aplus)).card := by
    intro n
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    rw [hAplusdef, Finset.mem_filter]
    refine ⟨Finset.mem_range.2 (hf_lt i), ?_, ?_⟩
    · have h1 : (f i : ℝ) ≤ (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * ξ) := by
        have hfl : ((⌊(b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * ξ)⌋₊ : ℕ) : ℝ)
            ≤ (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * ξ) :=
          Nat.floor_le (mul_nonneg hbk.le (Int.fract_nonneg _))
        simpa [hfdef] using hfl
      have h2 : (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * ξ) ≤ d * (b : ℝ) ^ k := by
        have h3 : (b : ℝ) ^ k * Int.fract ((b : ℝ) ^ i * ξ) ≤ (b : ℝ) ^ k * d :=
          mul_le_mul_of_nonneg_left hi.2.2 hbk.le
        linarith [h3]
      exact h1.trans h2
    · have hmem : Int.fract ((b : ℝ) ^ i * ξ) ∈
          Set.Ico ((f i : ℝ) / (b : ℝ) ^ k) (((f i : ℝ) + 1) / (b : ℝ) ^ k) :=
        (floor_eq_iff_mem_Ico hb (Int.fract_nonneg _) (Int.fract_lt_one _) k (f i)).1 rfl
      have h1 : Int.fract ((b : ℝ) ^ i * ξ) * (b : ℝ) ^ k < (f i : ℝ) + 1 := by
        have := (lt_div_iff₀ hbk).1 hmem.2
        linarith [this]
      have h2 : c * (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ i * ξ) * (b : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hi.2.1 hbk.le
      linarith
  have hsumlim : ∀ A : Finset ℕ, (∀ m ∈ A, m < b ^ k) →
      Tendsto (fun n : ℕ => (∑ m ∈ A, (((Finset.range n).filter (fun i => f i = m)).card : ℝ)) / n)
        atTop (nhds (A.card / (b : ℝ) ^ k)) := by
    intro A hA
    have hsumtendsto := tendsto_finsetSum A (fun m hm => hblock m (hA m hm))
    have hlim : (∑ m ∈ A, (1 : ℝ) / (b : ℝ) ^ k) = A.card / (b : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hlim] at hsumtendsto
    apply hsumtendsto.congr
    intro n
    rw [Finset.sum_div]
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 (hsumlim Aminus hAminus_lt)) (ε / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 (hsumlim Aplus
    (fun m hm => Finset.mem_range.1 (Finset.mem_filter.1 hm).1))) (ε / 2) (by positivity)
  refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn0 : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hdist1 := hN1 n hn1
  have hdist2 := hN2 n hn2
  rw [Real.dist_eq] at hdist1 hdist2 ⊢
  have hfreqlo : (∑ m ∈ Aminus, (((Finset.range n).filter (fun i => f i = m)).card : ℝ)) / n
      ≤ (((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈ Set.Icc c d)).card : ℝ) / n := by
    rw [← Nat.cast_sum, hsum Aminus n]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo n) hn0.le
  have hfreqhi : (((Finset.range n).filter
          (fun i => Int.fract ((b : ℝ) ^ i * ξ) ∈ Set.Icc c d)).card : ℝ) / n
      ≤ (∑ m ∈ Aplus, (((Finset.range n).filter (fun i => f i = m)).card : ℝ)) / n := by
    rw [← Nat.cast_sum, hsum Aplus n]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi n) hn0.le
  have hAminus_div : (d - c) - 2 / (b : ℝ) ^ k ≤ Aminus.card / (b : ℝ) ^ k := by
    rw [le_div_iff₀ hbk]
    have h1 : ((d - c) - 2 / (b : ℝ) ^ k) * (b : ℝ) ^ k = (d - c) * (b : ℝ) ^ k - 2 := by
      field_simp
    rw [h1]
    exact hAminus_card
  have hAplus_div : Aplus.card / (b : ℝ) ^ k ≤ (d - c) + 2 / (b : ℝ) ^ k := by
    rw [div_le_iff₀ hbk]
    have h1 : ((d - c) + 2 / (b : ℝ) ^ k) * (b : ℝ) ^ k = (d - c) * (b : ℝ) ^ k + 2 := by
      field_simp
    rw [h1]
    exact hAplus_card
  rw [abs_lt] at hdist1 hdist2 ⊢
  constructor <;> linarith

theorem isNormalInBase_iff_isEquidistributedModuloOne (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) :
    IsNormalInBase b ξ ↔ IsEquidistributedModuloOne fun n => (b : ℝ) ^ n * ξ :=
  ⟨normal_equidistributed hb ξ, equidistributed_normal hb ξ⟩


end Normal


section Borwein

/-- Signed distance from `n` to the nearest point where `sin` equals `1`,
i.e. the nearest `(4k+1)π/2`. -/
noncomputable def borweinDelta (n : ℕ+) : ℝ :=
  (n : ℝ) - Real.pi / 2 - 2 * Real.pi * round (((n : ℝ) - Real.pi / 2) / (2 * Real.pi))

lemma borweinDelta_abs_le (n : ℕ+) : |borweinDelta n| ≤ Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h : borweinDelta n
      = 2 * Real.pi * ((((n : ℝ) - Real.pi / 2) / (2 * Real.pi))
          - round (((n : ℝ) - Real.pi / 2) / (2 * Real.pi))) := by
    rw [borweinDelta]
    field_simp
  rw [h, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have hround := abs_sub_round (((n : ℝ) - Real.pi / 2) / (2 * Real.pi))
  have hle : |(((n : ℝ) - Real.pi / 2) / (2 * Real.pi))
      - round (((n : ℝ) - Real.pi / 2) / (2 * Real.pi))| ≤ 1 / 2 := hround
  calc 2 * Real.pi * |(((n : ℝ) - Real.pi / 2) / (2 * Real.pi))
        - round (((n : ℝ) - Real.pi / 2) / (2 * Real.pi))|
      ≤ 2 * Real.pi * (1 / 2) := by
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.pi := by ring

lemma sin_eq_cos_borweinDelta (n : ℕ+) : Real.sin (n : ℝ) = Real.cos (borweinDelta n) := by
  have h : (n : ℝ) = (borweinDelta n + Real.pi / 2)
      + round (((n : ℝ) - Real.pi / 2) / (2 * Real.pi)) * (2 * Real.pi) := by
    rw [borweinDelta]
    ring
  conv_lhs => rw [h]
  rw [Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]

lemma borwein_term_nonneg (n : ℕ+) :
    0 ≤ ((2 / 3 + 1 / 3 * Real.sin (n : ℝ)) ^ (n : ℕ)) / (n : ℝ) := by
  apply div_nonneg _ (by positivity)
  apply pow_nonneg
  have := Real.neg_one_le_cos (borweinDelta n)
  rw [← sin_eq_cos_borweinDelta] at this
  linarith

lemma borwein_term_le (n : ℕ+) :
    ((2 / 3 + 1 / 3 * Real.sin (n : ℝ)) ^ (n : ℕ)) / (n : ℝ)
      ≤ Real.exp (-(2 / (3 * Real.pi ^ 2)) * (n : ℝ) * (borweinDelta n) ^ 2) / (n : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  set δ := borweinDelta n with hδdef
  have hδ : |δ| ≤ Real.pi := borweinDelta_abs_le n
  have hcos : Real.cos δ ≤ 1 - 2 / Real.pi ^ 2 * δ ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq hδ
  have hbase : 2 / 3 + 1 / 3 * Real.sin (n : ℝ) = 1 - (1 - Real.cos δ) / 3 := by
    rw [sin_eq_cos_borweinDelta]
    ring
  set t : ℝ := (1 - Real.cos δ) / 3 with htdef
  have ht0 : 0 ≤ t := by
    rw [htdef]
    have := Real.cos_le_one δ
    positivity
  have ht1 : t ≤ 1 := by
    rw [htdef]
    have := Real.neg_one_le_cos δ
    linarith
  have hpow : (2 / 3 + 1 / 3 * Real.sin (n : ℝ)) ^ (n : ℕ)
      ≤ Real.exp (-((n : ℝ) * t)) := by
    rw [hbase]
    have h1 : (1 - t) ^ (n : ℕ) ≤ (Real.exp (-t)) ^ (n : ℕ) := by
      apply pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 - t)
      have h2 : 1 - t ≤ Real.exp (-t) := by
        have h3 := Real.add_one_le_exp (-t)
        linarith
      exact h2
    have h2 : (Real.exp (-t)) ^ (n : ℕ) = Real.exp (-((n : ℝ) * t)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [h2] at h1
  have htexp : Real.exp (-((n : ℝ) * t))
      ≤ Real.exp (-(2 / (3 * Real.pi ^ 2)) * (n : ℝ) * δ ^ 2) := by
    apply Real.exp_le_exp.2
    have htge : (2 / (3 * Real.pi ^ 2)) * δ ^ 2 ≤ t := by
      have h4 : 2 / Real.pi ^ 2 * δ ^ 2 ≤ 1 - Real.cos δ := by linarith [hcos]
      have h5 : (2 / (3 * Real.pi ^ 2)) * δ ^ 2 = (2 / Real.pi ^ 2 * δ ^ 2) / 3 := by
        field_simp
      rw [htdef, h5]
      exact div_le_div_of_nonneg_right h4 (by norm_num)
    have := mul_le_mul_of_nonneg_left htge hn.le
    linarith [this]
  exact div_le_div_of_nonneg_right (hpow.trans htexp) hn.le

/-- Conditional Borwein convergence: the series converges as soon as the
exponential majorant obtained from the sine bound is summable. The remaining
mathematical input is exactly the summability of that majorant, which in the
literature comes from an irrationality measure for `π`. -/
theorem borwein_sine_series_of_majorant_summable
    (H : Summable fun n : ℕ+ =>
      Real.exp (-(2 / (3 * Real.pi ^ 2)) * (n : ℝ) * (borweinDelta n) ^ 2) / (n : ℝ)) :
    Summable fun n : ℕ+ => ((2 / 3 + 1 / 3 * Real.sin (n : ℝ)) ^ (n : ℕ)) / (n : ℝ) :=
  Summable.of_nonneg_of_le borwein_term_nonneg borwein_term_le H

end Borwein


end Batch3

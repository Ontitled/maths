import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

open Finset

namespace Maths.OEIS.A000010

/-- Triples `(a, b, c) ∈ [1, n]³` with `n * c = a * b + 1`. -/
def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    fun t => n * t.2.2 = t.1 * t.2.1 + 1

/-- Number of such triples. -/
def tripleCount (n : ℕ) : ℕ := (triples n).card

lemma mem_triples {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ triples n ↔
      1 ≤ t.1 ∧ t.1 ≤ n ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ n ∧
        1 ≤ t.2.2 ∧ t.2.2 ≤ n ∧ n * t.2.2 = t.1 * t.2.1 + 1 := by
  constructor
  · intro ht
    simp only [triples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at ht
    exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2.1.1, ht.1.2.1.2,
      ht.1.2.2.1, ht.1.2.2.2, ht.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [triples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, h7⟩

/-- The equation forces `a * b = -1` in `ZMod n`. -/
lemma mul_eq_neg_one {n a b c : ℕ} (h : n * c = a * b + 1) :
    (a : ZMod n) * (b : ZMod n) = -1 := by
  have h0 : ((a * b + 1 : ℕ) : ZMod n) = 0 := by
    have hcast : ((n * c : ℕ) : ZMod n) = ((a * b + 1 : ℕ) : ZMod n) := by
      rw [h]
    simpa using hcast.symm
  have h1 : (a : ZMod n) * (b : ZMod n) + 1 = 0 := by
    have := h0
    push_cast at this
    exact this
  exact eq_neg_of_add_eq_zero_left h1

/-- The unit of `ZMod n` determined by a solution of `n * c = a * b + 1`. -/
def unitOfEq {n a b c : ℕ} (h : n * c = a * b + 1) : (ZMod n)ˣ where
  val := (a : ZMod n)
  inv := -(b : ZMod n)
  val_inv := by
    have hm := mul_eq_neg_one h
    rw [mul_neg, hm, neg_neg]
  inv_val := by
    have hm := mul_eq_neg_one h
    rw [neg_mul, mul_comm, hm, neg_neg]

lemma fst_lt_of_mem {n : ℕ} (hn : 1 < n) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ triples n) : t.1 < n := by
  haveI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨_, han, _, _, _, _, h⟩ := mem_triples.mp ht
  by_contra hge
  have ha : t.1 = n := le_antisymm han (le_of_not_gt hge)
  have hm := mul_eq_neg_one h
  rw [ha] at hm
  simp at hm

lemma snd_lt_of_mem {n : ℕ} (hn : 1 < n) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ triples n) : t.2.1 < n := by
  haveI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨_, _, _, hbn, _, _, h⟩ := mem_triples.mp ht
  by_contra hge
  have hb : t.2.1 = n := le_antisymm hbn (le_of_not_gt hge)
  have hm := mul_eq_neg_one h
  rw [hb] at hm
  simp at hm

/-- Map a triple to its unit. -/
def unitOfTriple {n : ℕ} (hn : 1 < n) (t : ℕ × ℕ × ℕ)
    (ht : t ∈ triples n) : (ZMod n)ˣ :=
  unitOfEq (mem_triples.mp ht).2.2.2.2.2.2

@[simp] lemma unitOfTriple_val {n : ℕ} (hn : 1 < n) (t : ℕ × ℕ × ℕ)
    (ht : t ∈ triples n) :
    ((unitOfTriple hn t ht : (ZMod n)ˣ) : ZMod n) = (t.1 : ZMod n) :=
  rfl

lemma val_pos_of_unit {n : ℕ} (hn : 1 < n) (u : (ZMod n)ˣ) :
    0 < (u : ZMod n).val := by
  haveI : Fact (1 < n) := ⟨hn⟩
  haveI : NeZero n := ⟨by omega⟩
  by_contra h
  have hv : (u : ZMod n).val = 0 := Nat.eq_zero_of_not_pos h
  have hu : (u : ZMod n) = 0 := by
    rw [← ZMod.natCast_zmod_val (u : ZMod n), hv]
    simp
  exact Units.ne_zero u hu

/-- Map a unit back to a triple via least positive representatives. -/
def tripleOfUnit {n : ℕ} (u : (ZMod n)ˣ) : ℕ × ℕ × ℕ :=
  ((u : ZMod n).val,
    ((-u⁻¹ : (ZMod n)ˣ) : ZMod n).val,
    ((u : ZMod n).val * ((-u⁻¹ : (ZMod n)ˣ) : ZMod n).val + 1) / n)

lemma tripleOfUnit_mem {n : ℕ} (hn : 1 < n) (u : (ZMod n)ˣ) :
    tripleOfUnit u ∈ triples n := by
  haveI : Fact (1 < n) := ⟨hn⟩
  haveI : NeZero n := ⟨by omega⟩
  set a := (u : ZMod n).val with ha_def
  set b := ((-u⁻¹ : (ZMod n)ˣ) : ZMod n).val with hb_def
  have ha_lt : a < n := ZMod.val_lt _
  have hb_lt : b < n := ZMod.val_lt _
  have ha_pos : 0 < a := val_pos_of_unit hn u
  have hb_pos : 0 < b := val_pos_of_unit hn (-u⁻¹)
  have ha_cast : (a : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val _
  have hb_cast : (b : ZMod n) = ((-u⁻¹ : (ZMod n)ˣ) : ZMod n) :=
    ZMod.natCast_zmod_val _
  have hmul : (a : ZMod n) * (b : ZMod n) = -1 := by
    rw [ha_cast, hb_cast]
    simp [mul_neg]
  have hdvd : n ∣ a * b + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hmul]
    simp
  have heq : n * ((a * b + 1) / n) = a * b + 1 := Nat.mul_div_cancel' hdvd
  have hc_pos : 0 < (a * b + 1) / n := by
    by_contra h
    have h0 : (a * b + 1) / n = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at heq
    simp at heq
  have hc_le : (a * b + 1) / n ≤ n := by
    have hle : a * b + 1 ≤ n * n := by
      have h1 : a * b < n * b := Nat.mul_lt_mul_of_pos_right ha_lt hb_pos
      have h2 : n * b < n * n := Nat.mul_lt_mul_of_pos_left hb_lt (by omega)
      omega
    have hnc : n * ((a * b + 1) / n) ≤ n * n := by rw [heq]; exact hle
    exact Nat.le_of_mul_le_mul_left hnc (by omega)
  rw [mem_triples]
  exact ⟨ha_pos, le_of_lt ha_lt, hb_pos, le_of_lt hb_lt, hc_pos, hc_le, heq⟩

lemma tripleOfUnit_unitOfTriple {n : ℕ} (hn : 1 < n) (t : ℕ × ℕ × ℕ)
    (ht : t ∈ triples n) :
    tripleOfUnit (unitOfTriple hn t ht) = t := by
  haveI : NeZero n := ⟨by omega⟩
  have ha_lt : t.1 < n := fst_lt_of_mem hn ht
  have hb_lt : t.2.1 < n := snd_lt_of_mem hn ht
  obtain ⟨_, _, _, _, _, _, h⟩ := mem_triples.mp ht
  have h1 : (tripleOfUnit (unitOfTriple hn t ht)).1 = t.1 := by
    show ((unitOfTriple hn t ht : (ZMod n)ˣ) : ZMod n).val = t.1
    rw [unitOfTriple_val]
    exact ZMod.val_natCast_of_lt ha_lt
  have h2 : (tripleOfUnit (unitOfTriple hn t ht)).2.1 = t.2.1 := by
    show (((- (unitOfTriple hn t ht)⁻¹ : (ZMod n)ˣ)) : ZMod n).val = t.2.1
    have hcast : (((- (unitOfTriple hn t ht)⁻¹ : (ZMod n)ˣ)) : ZMod n)
        = (t.2.1 : ZMod n) := by
      simp [unitOfTriple, unitOfEq]
    rw [hcast]
    exact ZMod.val_natCast_of_lt hb_lt
  have h3 : (tripleOfUnit (unitOfTriple hn t ht)).2.2 = t.2.2 := by
    show (((unitOfTriple hn t ht : (ZMod n)ˣ) : ZMod n).val *
        (((- (unitOfTriple hn t ht)⁻¹ : (ZMod n)ˣ)) : ZMod n).val + 1) / n
      = t.2.2
    have ha' : ((unitOfTriple hn t ht : (ZMod n)ˣ) : ZMod n).val = t.1 := h1
    have hb' : (((- (unitOfTriple hn t ht)⁻¹ : (ZMod n)ˣ)) : ZMod n).val
        = t.2.1 := h2
    rw [ha', hb', ← h]
    exact Nat.mul_div_cancel_left _ (by omega)
  exact Prod.ext h1 (Prod.ext h2 h3)

lemma unitOfTriple_tripleOfUnit {n : ℕ} (hn : 1 < n) (u : (ZMod n)ˣ) :
    unitOfTriple hn (tripleOfUnit u) (tripleOfUnit_mem hn u) = u := by
  haveI : NeZero n := ⟨by omega⟩
  apply Units.ext
  rw [unitOfTriple_val]
  exact ZMod.natCast_zmod_val _

/-- Irwin's identity. -/
theorem irwin_totient_triple_count {n : ℕ} (hn : 1 < n) :
    tripleCount n = Nat.totient n := by
  haveI : NeZero n := ⟨by omega⟩
  unfold tripleCount
  calc (triples n).card
      = (Finset.univ : Finset (ZMod n)ˣ).card :=
        Finset.card_bij' (unitOfTriple hn) (fun u _ => tripleOfUnit u)
          (fun t _ => Finset.mem_univ _)
          (fun u _ => tripleOfUnit_mem hn u)
          (fun t ht => tripleOfUnit_unitOfTriple hn t ht)
          (fun u _ => unitOfTriple_tripleOfUnit hn u)
    _ = Fintype.card (ZMod n)ˣ := Finset.card_univ
    _ = Nat.totient n := ZMod.card_units_eq_totient n

end Maths.OEIS.A000010

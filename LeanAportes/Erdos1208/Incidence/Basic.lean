/-
Copyright 2026 Gonzalo Olivares Velázquez.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-! # Points and circles in the plane

`Point` is the Euclidean plane; a circle is a pair (center, radius). Three distinct points lie on at
most one circle, so two distinct circles share at most two points, and the incidence graph has no
`K_{3,2}`. The Kővári–Sós–Turán count gives `I(P, C) ≤ 2 |C| + |C|^{2/3} |P|`. -/

namespace LeanAportes.Erdos1208

open Finset Real

/-- The Euclidean plane. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Number of incidences between points and circles (center, radius). -/
noncomputable def incidences (P : Finset Point) (C : Finset (Point × ℝ)) : ℕ :=
  ((P ×ˢ C).filter fun x => dist x.1 x.2.1 = x.2.2).card

namespace Incidence

theorem dist_eq_iff (p c : Point) (r : ℝ) :
    dist p c = r ↔ 0 ≤ r ∧ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  constructor
  · rintro rfl
    exact ⟨sqrt_nonneg _, (sq_sqrt (by positivity)).symm⟩
  · rintro ⟨hr, h⟩
    rw [h, sqrt_sq hr]

theorem point_ext {p q : Point} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Real-coordinate form: three distinct points on two circles force equal centers. -/
theorem center_eq_of_three (x1 y1 x2 y2 x3 y3 a b r a' b' r' : ℝ)
    (h1 : (x1 - a) ^ 2 + (y1 - b) ^ 2 = r ^ 2) (h2 : (x2 - a) ^ 2 + (y2 - b) ^ 2 = r ^ 2)
    (h3 : (x3 - a) ^ 2 + (y3 - b) ^ 2 = r ^ 2)
    (h1' : (x1 - a') ^ 2 + (y1 - b') ^ 2 = r' ^ 2) (h2' : (x2 - a') ^ 2 + (y2 - b') ^ 2 = r' ^ 2)
    (h3' : (x3 - a') ^ 2 + (y3 - b') ^ 2 = r' ^ 2)
    (h12 : x1 ≠ x2 ∨ y1 ≠ y2) (h13 : x1 ≠ x3 ∨ y1 ≠ y3) (h23 : x2 ≠ x3 ∨ y2 ≠ y3) :
    a = a' ∧ b = b' := by
  have L12 : (x2 - x1) * (a - a') + (y2 - y1) * (b - b') = 0 := by
    linear_combination (h1 - h2 - h1' + h2') / 2
  have L13 : (x3 - x1) * (a - a') + (y3 - y1) * (b - b') = 0 := by
    linear_combination (h1 - h3 - h1' + h3') / 2
  have E12 : 2 * ((x2 - x1) * (a - x1) + (y2 - y1) * (b - y1)) = (x2 - x1) ^ 2 + (y2 - y1) ^ 2 := by
    linear_combination h1 - h2
  have E13 : 2 * ((x3 - x1) * (a - x1) + (y3 - y1) * (b - y1)) = (x3 - x1) ^ 2 + (y3 - y1) ^ 2 := by
    linear_combination h1 - h3
  have hsq : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by
    intro u v h
    have hu : u ^ 2 = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v ^ 2 = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact ⟨pow_eq_zero_iff (by norm_num) |>.mp hu, pow_eq_zero_iff (by norm_num) |>.mp hv⟩
  have hu : (x2 - x1) ^ 2 + (y2 - y1) ^ 2 ≠ 0 := by
    intro h
    obtain ⟨h0, h0'⟩ := hsq _ _ h
    rcases h12 with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  have hΔd1 : ((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)) * (a - a') = 0 := by
    linear_combination (y3 - y1) * L12 - (y2 - y1) * L13
  have hΔd2 : ((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)) * (b - b') = 0 := by
    linear_combination (x2 - x1) * L13 - (x3 - x1) * L12
  by_cases hΔ : (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) = 0
  · exfalso
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ((x3 - x1) * (x2 - x1) + (y3 - y1) * (y2 - y1)) /
        ((x2 - x1) ^ 2 + (y2 - y1) ^ 2) := ⟨_, rfl⟩
    have hw1 : x3 - x1 = l * (x2 - x1) := by
      rw [hl, div_mul_eq_mul_div, eq_div_iff hu]
      linear_combination (-(y2 - y1)) * hΔ
    have hw2 : y3 - y1 = l * (y2 - y1) := by
      rw [hl, div_mul_eq_mul_div, eq_div_iff hu]
      linear_combination (x2 - x1) * hΔ
    rw [hw1, hw2] at E13
    have hll : (l * (1 - l)) * ((x2 - x1) ^ 2 + (y2 - y1) ^ 2) = 0 := by
      linear_combination E13 - l * E12
    rcases mul_eq_zero.mp (mul_eq_zero.mp hll |>.resolve_right hu) with h | h
    · rw [h, zero_mul] at hw1 hw2
      rcases h13 with h' | h'
      · exact h' (by linarith)
      · exact h' (by linarith)
    · have : l = 1 := by linarith
      rw [this, one_mul] at hw1 hw2
      rcases h23 with h' | h'
      · exact h' (by linarith)
      · exact h' (by linarith)
  · constructor
    · have := (mul_eq_zero.mp hΔd1).resolve_left hΔ; linarith
    · have := (mul_eq_zero.mp hΔd2).resolve_left hΔ; linarith

theorem coord_ne {p q : Point} (h : p ≠ q) : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
  by_contra hc
  push Not at hc
  exact h (point_ext hc.1 hc.2)

/-- Three distinct points lie on at most one circle. -/
theorem circle_eq_of_three {p1 p2 p3 : Point} {c c' : Point × ℝ} (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h23 : p2 ≠ p3) (h1 : dist p1 c.1 = c.2) (h2 : dist p2 c.1 = c.2) (h3 : dist p3 c.1 = c.2)
    (h1' : dist p1 c'.1 = c'.2) (h2' : dist p2 c'.1 = c'.2) (h3' : dist p3 c'.1 = c'.2) :
    c = c' := by
  rw [dist_eq_iff] at h1 h2 h3 h1' h2' h3'
  obtain ⟨ha, hb⟩ := center_eq_of_three _ _ _ _ _ _ _ _ _ _ _ _ h1.2 h2.2 h3.2 h1'.2 h2'.2 h3'.2
    (coord_ne h12) (coord_ne h13) (coord_ne h23)
  have hcc : c.1 = c'.1 := point_ext ha hb
  have hr : c.2 = c'.2 := by
    have e1 := h1.2
    have e2 := h1'.2
    rw [ha, hb] at e1
    have : c.2 ^ 2 = c'.2 ^ 2 := by rw [← e1, ← e2]
    exact (sq_eq_sq₀ h1.1 h1'.1).mp this
  exact Prod.ext hcc hr

/-- Points of `P` on the circle `c`. -/
noncomputable def onCircle (P : Finset Point) (c : Point × ℝ) : Finset Point :=
  P.filter fun p => dist p c.1 = c.2

theorem incidences_eq_sum (P : Finset Point) (C : Finset (Point × ℝ)) :
    incidences P C = ∑ c ∈ C, (onCircle P c).card := by
  unfold incidences onCircle
  rw [card_eq_sum_ones, sum_filter, sum_product_right]
  refine sum_congr rfl fun c _ => ?_
  rw [card_eq_sum_ones, sum_filter]

theorem incidences_eq_sum_points (P : Finset Point) (C : Finset (Point × ℝ)) :
    incidences P C = ∑ p ∈ P, (C.filter fun c => dist p c.1 = c.2).card := by
  unfold incidences
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [card_eq_sum_ones, sum_filter]

/-- Each triple of points of `P` lies on at most one circle of `C`. -/
theorem sum_choose_three_le (P : Finset Point) (C : Finset (Point × ℝ)) :
    ∑ c ∈ C, ((onCircle P c).card.choose 3) ≤ P.card.choose 3 := by
  classical
  calc ∑ c ∈ C, ((onCircle P c).card.choose 3)
      = ∑ c ∈ C, (powersetCard 3 (onCircle P c)).card := by simp only [card_powersetCard]
    _ = (C.sigma fun c => powersetCard 3 (onCircle P c)).card := (card_sigma _ _).symm
    _ ≤ (powersetCard 3 P).card := ?_
    _ = P.card.choose 3 := card_powersetCard _ _
  refine card_le_card_of_injOn (fun x => x.2) ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_sigma, mem_powersetCard] at hx ⊢
    exact ⟨hx.2.1.trans (filter_subset _ _), hx.2.2⟩
  · rintro ⟨c, T⟩ hx ⟨c', T'⟩ hx' (hTT : T = T')
    subst hTT
    simp only [mem_coe, mem_sigma, mem_powersetCard] at hx hx'
    obtain ⟨p1, p2, p3, h12, h13, h23, rfl⟩ := card_eq_three.mp hx.2.2
    have hm : ∀ q ∈ ({p1, p2, p3} : Finset Point), ∀ e : Point × ℝ,
        {p1, p2, p3} ⊆ onCircle P e → dist q e.1 = e.2 :=
      fun q hq e he => (mem_filter.mp (he hq)).2
    have hc := circle_eq_of_three h12 h13 h23 (hm p1 (by simp) c hx.2.1)
      (hm p2 (by simp) c hx.2.1) (hm p3 (by simp) c hx.2.1) (hm p1 (by simp) c' hx'.2.1)
      (hm p2 (by simp) c' hx'.2.1) (hm p3 (by simp) c' hx'.2.1)
    rw [hc]

/-- Kővári–Sós–Turán for points and circles, cubed form: `(I - 2|C|)³ ≤ |C|² |P|³`. -/
theorem kst_cube (P : Finset Point) (C : Finset (Point × ℝ)) :
    ((incidences P C : ℝ) - 2 * C.card) ^ 3 ≤ (C.card : ℝ) ^ 2 * (P.card : ℝ) ^ 3 := by
  classical
  set x : Point × ℝ → ℝ := fun c => max ((onCircle P c).card - 2 : ℝ) 0 with hx
  have hx0 : ∀ c, 0 ≤ x c := fun c => le_max_right _ _
  have hI : (incidences P C : ℝ) - 2 * C.card ≤ ∑ c ∈ C, x c := by
    rw [incidences_eq_sum]
    push_cast
    have : ∑ c ∈ C, ((onCircle P c).card : ℝ) - 2 * C.card = ∑ c ∈ C, (((onCircle P c).card : ℝ) - 2) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    rw [this]
    exact sum_le_sum fun c _ => le_max_left _ _
  have hcube : ∀ c, x c ^ 3 ≤ (((onCircle P c).card.descFactorial 3 : ℕ) : ℝ) := by
    intro c
    simp only [x]
    obtain ⟨j, hj⟩ | hk : (∃ j, (onCircle P c).card = j + 3) ∨ (onCircle P c).card ≤ 2 := by
      rcases le_or_gt (onCircle P c).card 2 with h | h
      · exact Or.inr h
      · exact Or.inl ⟨(onCircle P c).card - 3, by omega⟩
    · have hdf : (j + 3).descFactorial 3 = (j + 1) * (j + 2) * (j + 3) := by
        simp [Nat.descFactorial_succ]; ring
      rw [hj, hdf]
      push_cast
      have : max ((j : ℝ) + 3 - 2) 0 = j + 1 := by
        rw [max_eq_left (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]; ring
      rw [this]
      have hj0 : (0 : ℝ) ≤ j := by positivity
      nlinarith [mul_nonneg hj0 hj0, mul_nonneg (mul_nonneg hj0 hj0) hj0]
    · have : ((onCircle P c).card : ℝ) - 2 ≤ 0 := by
        have : ((onCircle P c).card : ℝ) ≤ 2 := by exact_mod_cast hk
        linarith
      rw [max_eq_right this, zero_pow (by norm_num)]
      exact Nat.cast_nonneg _
  have hsum3 : ∑ c ∈ C, x c ^ 3 ≤ (P.card : ℝ) ^ 3 := by
    calc ∑ c ∈ C, x c ^ 3 ≤ ∑ c ∈ C, (((onCircle P c).card.descFactorial 3 : ℕ) : ℝ) :=
          sum_le_sum fun c _ => hcube c
      _ = ((∑ c ∈ C, (onCircle P c).card.descFactorial 3 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((P.card.descFactorial 3 : ℕ) : ℝ) := by
          refine Nat.cast_le.mpr ?_
          simp_rw [Nat.descFactorial_eq_factorial_mul_choose]
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ (sum_choose_three_le P C)
      _ ≤ (P.card : ℝ) ^ 3 := by exact_mod_cast Nat.descFactorial_le_pow _ 3
  have hpm : (∑ c ∈ C, x c) ^ 3 ≤ (C.card : ℝ) ^ 2 * ∑ c ∈ C, x c ^ 3 := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := C) (f := x) (p := 3)
      (by norm_num) (fun c _ => hx0 c)
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at h
    simp only [rpow_natCast] at h
    exact h
  rcases le_or_gt ((incidences P C : ℝ) - 2 * C.card) 0 with hneg | hpos
  · have : ((incidences P C : ℝ) - 2 * C.card) ^ 3 ≤ 0 := by
      have := pow_le_pow_left₀ (le_refl 0) (show (0:ℝ) ≤ 0 from le_refl 0) 3
      nlinarith [sq_nonneg ((incidences P C : ℝ) - 2 * C.card)]
    have : (0 : ℝ) ≤ (C.card : ℝ) ^ 2 * (P.card : ℝ) ^ 3 := by positivity
    linarith
  · calc ((incidences P C : ℝ) - 2 * C.card) ^ 3 ≤ (∑ c ∈ C, x c) ^ 3 :=
          pow_le_pow_left₀ hpos.le hI 3
      _ ≤ (C.card : ℝ) ^ 2 * ∑ c ∈ C, x c ^ 3 := hpm
      _ ≤ (C.card : ℝ) ^ 2 * (P.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hsum3 (by positivity)

/-- Kővári–Sós–Turán for points and circles: `I(P, C) ≤ 2 |C| + |C|^{2/3} |P|`. -/
theorem kst (P : Finset Point) (C : Finset (Point × ℝ)) :
    (incidences P C : ℝ) ≤ 2 * C.card + (C.card : ℝ) ^ (2 / 3 : ℝ) * P.card := by
  rcases le_or_gt ((incidences P C : ℝ) - 2 * C.card) 0 with h | h
  · have : 0 ≤ (C.card : ℝ) ^ (2 / 3 : ℝ) * P.card := by positivity
    linarith
  · have h3 := kst_cube P C
    have hr : (C.card : ℝ) ^ 2 * (P.card : ℝ) ^ 3 = ((C.card : ℝ) ^ (2 / 3 : ℝ) * P.card) ^ 3 := by
      rw [mul_pow, ← rpow_natCast ((C.card : ℝ) ^ (2 / 3 : ℝ)), ← rpow_mul (by positivity)]
      norm_num
    rw [hr] at h3
    have := le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h3
    linarith

/-- Two distinct circles share at most two points of `P`. -/
theorem card_common_le_two (P : Finset Point) {c c' : Point × ℝ} (hne : c ≠ c') :
    (P.filter fun p => dist p c.1 = c.2 ∧ dist p c'.1 = c'.2).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ _ from hlt)
  obtain ⟨a, b, e, hab, hae, hbe, rfl⟩ := card_eq_three.mp hT3
  have hm : ∀ y ∈ ({a, b, e} : Finset Point), dist y c.1 = c.2 ∧ dist y c'.1 = c'.2 :=
    fun y hy => (mem_filter.mp (hT hy)).2
  have ha := hm a (by simp)
  have hb := hm b (by simp)
  have he := hm e (by simp)
  exact hne (circle_eq_of_three hab hae hbe ha.1 hb.1 he.1 ha.2 hb.2 he.2)

/-- Two distinct circles share at most two points, so `I(P, C) ≤ |P| + 2 |C|²`. -/
theorem incidences_le_points_add (P : Finset Point) (C : Finset (Point × ℝ)) :
    (incidences P C : ℝ) ≤ P.card + 2 * (C.card : ℝ) ^ 2 := by
  classical
  set dg : Point → ℕ := fun p => (C.filter fun c => dist p c.1 = c.2).card with hdg
  have h1 : ∀ p, (dg p : ℝ) ≤ 1 + ((dg p * dg p - dg p : ℕ) : ℝ) := by
    intro p
    rcases Nat.lt_or_ge (dg p) 2 with h | h
    · have : (dg p : ℝ) ≤ 1 := by exact_mod_cast (show dg p ≤ 1 by omega)
      have : (0 : ℝ) ≤ ((dg p * dg p - dg p : ℕ) : ℝ) := by positivity
      linarith
    · have hle : dg p ≤ dg p * dg p := Nat.le_mul_self _
      rw [Nat.cast_sub hle]
      push_cast
      have : (2 : ℝ) ≤ dg p := by exact_mod_cast h
      nlinarith
  have hoff : ∀ p, (dg p * dg p - dg p) =
      (C.offDiag.filter fun q => dist p q.1.1 = q.1.2 ∧ dist p q.2.1 = q.2.2).card := by
    intro p
    rw [← offDiag_card]
    congr 1
    ext q
    simp only [mem_offDiag, mem_filter]
    tauto
  have h2 : ∑ p ∈ P, (dg p * dg p - dg p) ≤ 2 * (C.card * C.card) := by
    simp_rw [hoff, card_filter]
    rw [sum_comm]
    calc ∑ q ∈ C.offDiag, ∑ p ∈ P,
          (if dist p q.1.1 = q.1.2 ∧ dist p q.2.1 = q.2.2 then 1 else 0)
        = ∑ q ∈ C.offDiag,
            (P.filter fun p => dist p q.1.1 = q.1.2 ∧ dist p q.2.1 = q.2.2).card := by
          simp_rw [card_filter]
      _ ≤ ∑ _q ∈ C.offDiag, 2 :=
          sum_le_sum fun q hq => card_common_le_two P (mem_offDiag.mp hq).2.2
      _ = 2 * C.offDiag.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (C.card * C.card) := by
          rw [offDiag_card]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [incidences_eq_sum_points]
  push_cast
  calc ∑ p ∈ P, (dg p : ℝ) ≤ ∑ p ∈ P, (1 + ((dg p * dg p - dg p : ℕ) : ℝ)) :=
        sum_le_sum fun p _ => h1 p
    _ = P.card + ((∑ p ∈ P, (dg p * dg p - dg p) : ℕ) : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.cast_sum]
    _ ≤ P.card + 2 * (C.card : ℝ) ^ 2 := by
        have : ((∑ p ∈ P, (dg p * dg p - dg p) : ℕ) : ℝ) ≤ ((2 * (C.card * C.card) : ℕ) : ℝ) :=
          by exact_mod_cast h2
        have e : ((2 * (C.card * C.card) : ℕ) : ℝ) = 2 * (C.card : ℝ) ^ 2 := by push_cast; ring
        linarith

end Incidence

end LeanAportes.Erdos1208

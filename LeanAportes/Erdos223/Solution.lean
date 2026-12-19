/-
Copyright 2026 The Formal Conjectures Authors.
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

/-! The definitions of `Erdos223` up to `extremal`, the lemmas proved there up to
`extremal_eq_iff` and the statement `Erdos223.erdos_223.variants.planar` are copied verbatim from
google-deepmind/formal-conjectures (commit 30829e0ab), FormalConjectures/ErdosProblems/223.lean,
without the `@[category]` attribute. -/

namespace Erdos223

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Two-element subsets at distance 1; each unordered pair is counted once. -/
noncomputable def unitPairs {d : ℕ} (A : Finset (Space d)) : Finset (Finset (Space d)) := by
  classical
  exact (A.powersetCard 2).filter fun B => Metric.diam (B : Set (Space d)) = 1

noncomputable def pairCount {d : ℕ} (A : Finset (Space d)) : ℕ := (unitPairs A).card

/-- The original admissible sets: exactly n points, with diameter exactly 1. -/
def Configuration (d n : ℕ) (A : Finset (Space d)) : Prop :=
  A.card = n ∧ Metric.diam (A : Set (Space d)) = 1

/-- Attainable numbers of diameter pairs. -/
def attainable (d n : ℕ) : Set ℕ :=
  {m | ∃ A : Finset (Space d), Configuration d n A ∧ pairCount A = m}

/-- Maximum number of diameter pairs; attainment is proved below for d >= 1, n >= 2. -/
noncomputable def extremal (d n : ℕ) : ℕ := sSup (attainable d n)

/-- The pair representation has the intended metric interpretation. -/
theorem pair_mem_iff {d : ℕ} {A : Finset (Space d)} {x y : Space d} (hxy : x ≠ y) :
    {x, y} ∈ unitPairs A ↔ x ∈ A ∧ y ∈ A ∧ dist x y = 1 := by
  classical
  simp [unitPairs, Finset.mem_powersetCard, hxy, Metric.diam_pair, Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]

/-- The elementary upper bound, independently of any diameter hypothesis. -/
theorem pairCount_le_choose {d : ℕ} (A : Finset (Space d)) :
    pairCount A ≤ A.card.choose 2 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 2 A)

theorem attainable_bddAbove (d n : ℕ) : BddAbove (attainable d n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨A, hA, rfl⟩
  simpa [hA.1] using pairCount_le_choose A

theorem attainable_finite (d n : ℕ) : (attainable d n).Finite :=
  (attainable_bddAbove d n).finite

/-- Every configuration gives a genuine lower bound on the extremal function. -/
theorem pairCount_le_extremal {d n : ℕ} {A : Finset (Space d)}
    (hA : Configuration d n A) : pairCount A ≤ extremal d n :=
  le_csSup (attainable_bddAbove d n) ⟨A, hA, rfl⟩

theorem extremal_le_choose (d n : ℕ) : extremal d n ≤ n.choose 2 := by
  apply csSup_le'
  rintro m ⟨A, hA, rfl⟩
  simpa [hA.1] using pairCount_le_choose A

/-- Embed the real line isometrically as the first coordinate axis. -/
noncomputable def axis {d : ℕ} (hd : 0 < d) (t : ℝ) : Space d :=
  PiLp.single 2 ⟨0, hd⟩ t

@[simp]
theorem dist_axis {d : ℕ} (hd : 0 < d) (s t : ℝ) :
    dist (axis hd s) (axis hd t) = dist s t := by
  simp [axis]

theorem axis_injective {d : ℕ} (hd : 0 < d) : Function.Injective (axis hd) := by
  intro s t h
  apply dist_eq_zero.mp
  rw [← dist_axis hd, h, dist_self]

/-- Equally spaced points provide a configuration for every valid d and n. -/
theorem configuration_exists {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ A : Finset (Space d), Configuration d n A := by
  classical
  let q : ℕ → ℝ := fun i => (i : ℝ) / (n - 1 : ℕ)
  let p : ℕ → Space d := fun i => axis hd (q i)
  let A := (Finset.range n).image p
  have hnpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hpinj : Function.Injective p := by
    intro i j hij
    have heq := axis_injective hd hij
    have hcast : (i : ℝ) = (j : ℝ) := (div_left_inj' hnpos.ne').mp heq
    exact_mod_cast hcast
  have hq (i : ℕ) (hi : i < n) : 0 ≤ q i ∧ q i ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hnpos.le
    · apply (div_le_one hnpos).mpr
      exact_mod_cast (show i ≤ n - 1 by omega)
  have hbound : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1 := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hi' := hq i (Finset.mem_range.mp hi)
    have hj' := hq j (Finset.mem_range.mp hj)
    change dist (axis hd (q i)) (axis hd (q j)) ≤ 1
    rw [dist_axis, Real.dist_eq, abs_le]
    constructor <;> linarith
  have hzero : p 0 ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hlast : p (n - 1) ∈ A :=
    Finset.mem_image.mpr ⟨n - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hdist : dist (p 0) (p (n - 1)) = 1 := by
    simp [p, q, hnpos.ne', Real.dist_eq]
  refine ⟨A, ?_, le_antisymm ?_ ?_⟩
  · simp [A, Finset.card_image_of_injective _ hpinj]
  · exact Metric.diam_le_of_forall_dist_le (by norm_num) hbound
  · rw [← hdist]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hzero hlast

theorem attainable_nonempty {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    (attainable d n).Nonempty := by
  obtain ⟨A, hA⟩ := configuration_exists hd hn
  exact ⟨pairCount A, A, hA, rfl⟩

/-- The supremum is an attained maximum, not a formal default value. -/
theorem extremal_attained {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ A : Finset (Space d), Configuration d n A ∧ pairCount A = extremal d n :=
  (attainable_nonempty hd hn).csSup_mem (attainable_finite d n)

/-- Exact universal-property characterization of the maximum. -/
theorem extremal_eq_iff {d n m : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    extremal d n = m ↔
      (∃ A : Finset (Space d), Configuration d n A ∧ pairCount A = m) ∧
      (∀ A : Finset (Space d), Configuration d n A → pairCount A ≤ m) := by
  constructor
  · intro h
    constructor
    · simpa [h] using extremal_attained hd hn
    · intro A hA
      simpa [h] using pairCount_le_extremal hA
  · rintro ⟨⟨A, hA, hm⟩, hub⟩
    apply le_antisymm
    · obtain ⟨B, hB, hmax⟩ := extremal_attained hd hn
      rw [← hmax]
      exact hub B hB
    · rw [← hm]
      exact pairCount_le_extremal hA

end Erdos223

open Erdos223 Real

namespace Aportes.Diam223

theorem nsq (x : Space 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-- Tres vectores unitarios del plano con productos internos en `[1/2, 1)`: los tres
determinantes no se anulan y uno tiene signo opuesto a los otros dos. -/
theorem signos {a0 a1 b0 b1 c0 c1 : ℝ} (ha : a0 ^ 2 + a1 ^ 2 = 1) (hb : b0 ^ 2 + b1 ^ 2 = 1)
    (hc : c0 ^ 2 + c1 ^ 2 = 1)
    (hab : 1 / 2 ≤ a0 * b0 + a1 * b1) (hab' : a0 * b0 + a1 * b1 < 1)
    (hbc : 1 / 2 ≤ b0 * c0 + b1 * c1) (hbc' : b0 * c0 + b1 * c1 < 1)
    (hac : 1 / 2 ≤ a0 * c0 + a1 * c1) (hac' : a0 * c0 + a1 * c1 < 1) :
    let d1 := b0 * c1 - b1 * c0
    let d2 := c0 * a1 - c1 * a0
    let d3 := a0 * b1 - a1 * b0
    (d1 * d2 < 0 ∧ d3 * d2 < 0) ∨ (d2 * d1 < 0 ∧ d3 * d1 < 0) ∨ (d1 * d3 < 0 ∧ d2 * d3 < 0) := by
  intro d1 d2 d3
  have e1 : d1 ^ 2 = 1 - (b0 * c0 + b1 * c1) ^ 2 := by
    simp only [d1]; linear_combination (b0 ^ 2 + b1 ^ 2) * hc + hb
  have e2 : d2 ^ 2 = 1 - (a0 * c0 + a1 * c1) ^ 2 := by
    simp only [d2]; linear_combination (a0 ^ 2 + a1 ^ 2) * hc + ha
  have e3 : d3 ^ 2 = 1 - (a0 * b0 + a1 * b1) ^ 2 := by
    simp only [d3]; linear_combination (a0 ^ 2 + a1 ^ 2) * hb + ha
  have n1 : d1 ≠ 0 := by intro h; rw [h] at e1; nlinarith
  have n2 : d2 ≠ 0 := by intro h; rw [h] at e2; nlinarith
  have n3 : d3 ≠ 0 := by intro h; rw [h] at e3; nlinarith
  have key : d1 + d2 * (a0 * b0 + a1 * b1) + d3 * (a0 * c0 + a1 * c1) = 0 := by
    simp only [d1, d2, d3]; linear_combination (-(b0 * c1 - b1 * c0)) * ha
  rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n3 with h3 | h3
  · exfalso; nlinarith [mul_nonneg (neg_nonneg.2 h2.le) (sub_nonneg.2 hab), mul_nonneg (neg_nonneg.2 h3.le) (sub_nonneg.2 hac)]
  · exact Or.inr (Or.inr ⟨mul_neg_of_neg_of_pos h1 h3, mul_neg_of_neg_of_pos h2 h3⟩)
  · exact Or.inl ⟨mul_neg_of_neg_of_pos h1 h2, mul_neg_of_neg_of_pos h3 h2⟩
  · exact Or.inr (Or.inl ⟨mul_neg_of_pos_of_neg h2 h1, mul_neg_of_pos_of_neg h3 h1⟩)
  · exact Or.inr (Or.inl ⟨mul_neg_of_neg_of_pos h2 h1, mul_neg_of_neg_of_pos h3 h1⟩)
  · exact Or.inl ⟨mul_neg_of_pos_of_neg h1 h2, mul_neg_of_pos_of_neg h3 h2⟩
  · exact Or.inr (Or.inr ⟨mul_neg_of_pos_of_neg h1 h3, mul_neg_of_pos_of_neg h2 h3⟩)
  · exfalso; nlinarith [mul_nonneg h2.le (sub_nonneg.2 hab), mul_nonneg h3.le (sub_nonneg.2 hac)]

theorem coef {x y : ℝ} (h : x * y < 0) : 0 ≤ -x / y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  rw [show -x / y = -(x * y) / (y * y) by field_simp]
  exact div_nonneg (by linarith) (mul_self_nonneg y)

/-- Datos de un vector del plano a partir de distancias. -/
theorem prod_of_dist {v a b : Space 2} (ha : dist a v = 1) (hb : dist b v = 1)
    (hab : dist a b ≤ 1) (hne : a ≠ b) :
    1 / 2 ≤ (a - v) 0 * (b - v) 0 + (a - v) 1 * (b - v) 1 ∧
      (a - v) 0 * (b - v) 0 + (a - v) 1 * (b - v) 1 < 1 := by
  rw [dist_eq_norm] at ha hb hab
  have hA := nsq (a - v); have hB := nsq (b - v); have hAB := nsq (a - b)
  rw [ha] at hA; rw [hb] at hB
  have h1 : ‖a - b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a - b)]
  have h2 : 0 < ‖a - b‖ ^ 2 := by
    have : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have c0 : (a - b) 0 = (a - v) 0 - (b - v) 0 := by simp
  have c1 : (a - b) 1 = (a - v) 1 - (b - v) 1 := by simp
  rw [c0, c1] at hAB
  constructor <;> nlinarith

theorem unit_of_dist {v a : Space 2} (ha : dist a v = 1) : (a - v) 0 ^ 2 + (a - v) 1 ^ 2 = 1 := by
  rw [← nsq, ← dist_eq_norm, ha]; norm_num

/-- Entre tres vecinos distintos de `v` a distancia 1, a distancias mutuas a lo más 1, uno está
en el cono de los otros dos. -/
theorem cono {v a b c : Space 2} (ha : dist a v = 1) (hb : dist b v = 1) (hc : dist c v = 1)
    (hab : dist a b ≤ 1) (hbc : dist b c ≤ 1) (hac : dist a c ≤ 1)
    (nab : a ≠ b) (nbc : b ≠ c) (nac : a ≠ c) :
    (∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ b - v = l • (a - v) + m • (c - v)) ∨
    (∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ a - v = l • (b - v) + m • (c - v)) ∨
    (∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ c - v = l • (a - v) + m • (b - v)) := by
  obtain ⟨p1, p1'⟩ := prod_of_dist ha hb hab nab
  obtain ⟨p2, p2'⟩ := prod_of_dist hb hc hbc nbc
  obtain ⟨p3, p3'⟩ := prod_of_dist ha hc hac nac
  have := signos (unit_of_dist ha) (unit_of_dist hb) (unit_of_dist hc) p1 p1' p2 p2' p3 p3'
  set A := a - v; set B := b - v; set C := c - v
  have idv : ∀ i, (B 0 * C 1 - B 1 * C 0) * A i + (C 0 * A 1 - C 1 * A 0) * B i +
      (A 0 * B 1 - A 1 * B 0) * C i = 0 := by
    intro i; fin_cases i <;> simp <;> ring
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : (C 0 * A 1 - C 1 * A 0) ≠ 0 := by intro h; rw [h] at h1; simp at h1
    refine Or.inl ⟨_, _, coef h1, coef h2, ?_⟩
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    linear_combination (idv i)
  · have hd : (B 0 * C 1 - B 1 * C 0) ≠ 0 := by intro h; rw [h] at h1; simp at h1
    refine Or.inr (Or.inl ⟨_, _, coef h1, coef h2, ?_⟩)
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    linear_combination (idv i)
  · have hd : (A 0 * B 1 - A 1 * B 0) ≠ 0 := by intro h; rw [h] at h1; simp at h1
    refine Or.inr (Or.inr ⟨_, _, coef h1, coef h2, ?_⟩)
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
    linear_combination (idv i)
/-- Si `b - v` es combinación no negativa de `a - v` y `c - v`, con `a`, `b`, `c` distintos a
distancia 1 de `v`, el único punto a distancia 1 de `b` y a lo más 1 de `a` y de `c` es `v`. -/
theorem eq_of_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v a b c w : E} (ha : ‖a - v‖ = 1) (hb : ‖b - v‖ = 1) (hc : ‖c - v‖ = 1)
    (hab : b ≠ a) (hcb : b ≠ c) (hac : a ≠ c) {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hcomb : b - v = l • (a - v) + m • (c - v))
    (hwa : ‖w - a‖ ≤ 1) (hwc : ‖w - c‖ ≤ 1) (hwb : ‖w - b‖ = 1) : w = v := by
  set A := a - v with hA
  set C := c - v with hC
  set x := w - v with hx
  have e1 : w - a = x - A := by simp [hx, hA]
  have e2 : w - c = x - C := by simp [hx, hC]
  have e3 : w - b = x - (b - v) := by simp [hx]
  rw [e1] at hwa
  rw [e2] at hwc
  rw [e3, hcomb] at hwb
  rw [hcomb] at hb
  have hA1 : ‖A‖ ^ 2 = 1 := by rw [ha]; norm_num
  have hC1 : ‖C‖ ^ 2 = 1 := by rw [hc]; norm_num
  have qa : ‖x - A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - A)]
  have qc : ‖x - C‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - C)]
  have qb : ‖x - (l • A + m • C)‖ ^ 2 = 1 := by rw [hwb]; norm_num
  have qB : ‖l • A + m • C‖ ^ 2 = 1 := by rw [hb]; norm_num
  rw [norm_sub_sq_real] at qa qc qb
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right] at qB
  rw [inner_add_right, inner_smul_right, inner_smul_right, norm_add_sq_real, norm_smul,
    norm_smul, inner_smul_left, inner_smul_right] at qb
  simp only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hm, conj_trivial] at qB qb
  rw [ha, hc] at qB qb
  -- `⟪A, C⟫ < 1` porque `A ≠ C`.
  have hAC : A ≠ C := by
    intro h; apply hac; simpa [hA, hC] using h
  have hdist : 0 < ‖A - C‖ ^ 2 := by
    have : 0 < ‖A - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAC)
    positivity
  rw [norm_sub_sq_real, hA1, hC1] at hdist
  -- `l > 0` y `m > 0`.
  have hl0 : 0 < l := by
    rcases hl.lt_or_eq with h | h
    · exact h
    · exfalso; subst h
      have : m = 1 := by nlinarith
      subst this
      apply hcb
      have h2 : b - v = c - v := by rw [← hC]; simpa using hcomb
      exact sub_left_inj.mp h2
  have hm0 : 0 < m := by
    rcases hm.lt_or_eq with h | h
    · exact h
    · exfalso; subst h
      have : l = 1 := by nlinarith
      subst this
      apply hab
      have h2 : b - v = a - v := by rw [← hA]; simpa using hcomb
      exact sub_left_inj.mp h2
  have hlm : 1 < l + m := by nlinarith [mul_pos hl0 hm0]
  have hxx : ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
  have : x = 0 := by
    have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp this
  rw [hx] at this
  exact sub_eq_zero.mp this

/-- Número de pares a distancia 1 que contienen a `x`. -/
noncomputable def deg (A : Finset (Space 2)) (x : Space 2) : ℕ := by
  classical exact ((unitPairs A).filter (x ∈ ·)).card

theorem mem_pair {A : Finset (Space 2)} {p : Finset (Space 2)} {x : Space 2}
    (hp : p ∈ unitPairs A) (hx : x ∈ p) :
    ∃ y, y ≠ x ∧ y ∈ A ∧ x ∈ A ∧ dist x y = 1 ∧ p = {x, y} := by
  classical
  simp only [unitPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp
  obtain ⟨⟨hsub, hcard⟩, hdiam⟩ := hp
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.coe_pair, Metric.diam_pair] at hdiam
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact ⟨b, hab.symm, hsub (by simp), hsub (by simp), hdiam, rfl⟩
  · rw [Finset.mem_singleton] at h; subst h
    exact ⟨a, hab, hsub (by simp), hsub (by simp), by rw [dist_comm]; exact hdiam,
      Finset.pair_comm _ _⟩

theorem deg_le_one {A : Finset (Space 2)} {b v : Space 2}
    (h : ∀ w ∈ A, dist w b = 1 → w = v) : deg A b ≤ 1 := by
  classical
  unfold deg
  refine (Finset.card_le_card (t := {{b, v}}) ?_).trans (Finset.card_singleton _).le
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨y, -, hyA, -, hd, rfl⟩ := mem_pair hp.1 hp.2
  rw [h y hyA (by rw [dist_comm]; exact hd), Finset.mem_singleton]

/-- Si un punto tiene tres o más pares a distancia 1, otro punto tiene a lo más uno. -/
theorem tres {A : Finset (Space 2)} (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) {v : Space 2}
    (hv : 2 < deg A v) : ∃ b ∈ A, deg A b ≤ 1 := by
  classical
  unfold deg at hv
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp hv
  rw [Finset.mem_filter] at hp hq hr
  obtain ⟨a, hav, haA, -, hda, rfl⟩ := mem_pair hp.1 hp.2
  obtain ⟨b, hbv, hbA, -, hdb, rfl⟩ := mem_pair hq.1 hq.2
  obtain ⟨c, hcv, hcA, -, hdc, rfl⟩ := mem_pair hr.1 hr.2
  have nab : a ≠ b := by rintro rfl; exact hpq rfl
  have nac : a ≠ c := by rintro rfl; exact hpr rfl
  have nbc : b ≠ c := by rintro rfl; exact hqr rfl
  rw [dist_comm] at hda hdb hdc
  have na : ‖a - v‖ = 1 := by rw [← dist_eq_norm]; exact hda
  have nb : ‖b - v‖ = 1 := by rw [← dist_eq_norm]; exact hdb
  have nc : ‖c - v‖ = 1 := by rw [← dist_eq_norm]; exact hdc
  have le : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ 1 := fun x hx y hy => by
    rw [← dist_eq_norm]; exact hA x hx y hy
  rcases cono hda hdb hdc (hA a haA b hbA) (hA b hbA c hcA) (hA a haA c hcA) nab nbc nac with
    ⟨l, m, hl, hm, hc⟩ | ⟨l, m, hl, hm, hc⟩ | ⟨l, m, hl, hm, hc⟩
  · refine ⟨b, hbA, deg_le_one (v := v) fun w hw hwb => ?_⟩
    exact eq_of_cone na nb nc (Ne.symm nab) nbc nac hl hm hc (le w hw a haA) (le w hw c hcA)
      (by rw [← dist_eq_norm]; exact hwb)
  · refine ⟨a, haA, deg_le_one (v := v) fun w hw hwa => ?_⟩
    exact eq_of_cone nb na nc nab (nac) nbc hl hm hc (le w hw b hbA) (le w hw c hcA)
      (by rw [← dist_eq_norm]; exact hwa)
  · refine ⟨c, hcA, deg_le_one (v := v) fun w hw hwc => ?_⟩
    exact eq_of_cone na nc nb (Ne.symm nac) (Ne.symm nbc) nab hl hm hc (le w hw a haA)
      (le w hw b hbA) (by rw [← dist_eq_norm]; exact hwc)

/-- Doble conteo: la suma de los grados es el doble del número de pares. -/
theorem suma_deg (A : Finset (Space 2)) : ∑ x ∈ A, deg A x = 2 * pairCount A := by
  classical
  have hsub : ∀ p ∈ unitPairs A, p ⊆ A ∧ p.card = 2 := by
    intro p hp
    simp only [unitPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp
    exact hp.1
  have : ∀ x, deg A x = ∑ p ∈ unitPairs A, if x ∈ p then 1 else 0 := by
    intro x; unfold deg; rw [Finset.card_filter]
  simp_rw [this]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ unitPairs A, (∑ x ∈ A, if x ∈ p then 1 else 0) = 2 := by
    intro p hp
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hsub p hp).1, (hsub p hp).2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, pairCount, mul_comm]

/-- Cota de Hopf y Pannwitz: `n` puntos del plano a distancias mutuas a lo más 1 tienen a lo más
`n` pares a distancia 1. -/
theorem pairCount_le_card (A : Finset (Space 2)) (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) :
    pairCount A ≤ A.card := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
  by_cases h : ∃ b ∈ A, deg A b ≤ 1
  · obtain ⟨b, hb, hdeg⟩ := h
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := unitPairs A) (fun p => b ∈ p)
    have hrest : ((unitPairs A).filter (fun p => b ∉ p)).card ≤ pairCount (A.erase b) := by
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp, hbp⟩ := hp
      simp only [unitPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp ⊢
      refine ⟨⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hbp (h ▸ hx), hp.1.1 hx⟩, hp.1.2⟩, hp.2⟩
    have hih := ih (A.erase b) (Finset.erase_ssubset hb)
      (fun x hx y hy => hA x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hcard := Finset.card_erase_of_mem hb
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨b, hb⟩
    have hdeg' : ((unitPairs A).filter (fun p => b ∈ p)).card ≤ 1 := by
      unfold deg at hdeg; convert hdeg
    unfold pairCount
    omega
  · simp only [not_exists, not_and, not_le] at h
    have h2 : ∀ x ∈ A, deg A x ≤ 2 := by
      intro x hx
      by_contra hc
      obtain ⟨b, hb, hb1⟩ := tres hA (lt_of_not_ge hc)
      exact absurd hb1 (not_le.mpr (h b hb))
    have := suma_deg A
    have := Finset.sum_le_sum h2
    rw [Finset.sum_const, smul_eq_mul] at this
    omega

/-- El punto de ángulo `t` en la circunferencia unidad. -/
noncomputable def Q (t : ℝ) : Space 2 := !₂[Real.cos t, Real.sin t]

theorem Q0 (t : ℝ) : Q t 0 = Real.cos t := by simp [Q]

theorem Q1 (t : ℝ) : Q t 1 = Real.sin t := by simp [Q]

theorem dist_Q_sq (s t : ℝ) : dist (Q s) (Q t) ^ 2 = 2 - 2 * Real.cos (s - t) := by
  rw [dist_eq_norm, nsq]
  simp only [PiLp.sub_apply, Q0, Q1, Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq t

theorem dist_Q_zero (t : ℝ) : dist (Q t) 0 = 1 := by
  have h : dist (Q t) 0 ^ 2 = 1 := by
    rw [dist_eq_norm, sub_zero, nsq, Q0, Q1]
    linear_combination Real.sin_sq_add_cos_sq t
  nlinarith [dist_nonneg (x := Q t) (y := 0)]

theorem Q_ne_zero (t : ℝ) : Q t ≠ 0 := by
  intro h; have := dist_Q_zero t; rw [h, dist_self] at this; norm_num at this

/-- Dos ángulos de `[0, π/3]` dan puntos a distancia a lo más 1. -/
theorem dist_Q_le {s t : ℝ} (hs : s ∈ Set.Icc 0 (π / 3)) (ht : t ∈ Set.Icc 0 (π / 3)) :
    dist (Q s) (Q t) ≤ 1 := by
  have hc : 1 / 2 ≤ Real.cos (s - t) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have := dist_Q_sq s t
  nlinarith [dist_nonneg (x := Q s) (y := Q t)]

theorem dist_Q_extremos : dist (Q 0) (Q (π / 3)) = 1 := by
  have h := dist_Q_sq 0 (π / 3)
  rw [zero_sub, Real.cos_neg, Real.cos_pi_div_three] at h
  have h0 := dist_nonneg (x := Q 0) (y := Q (π / 3))
  exact le_antisymm (by nlinarith) (by nlinarith)

theorem Q_inj {s t : ℝ} (hs : s ∈ Set.Icc 0 (π / 3)) (ht : t ∈ Set.Icc 0 (π / 3))
    (h : Q s = Q t) : s = t := by
  have h0 : Real.cos s = Real.cos t := by rw [← Q0, ← Q0, h]
  exact Real.injOn_cos ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
    ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩ h0

/-- Ángulos `θ i = (π/3)·i/k`, para `i ≤ k`. -/
noncomputable def θ (k i : ℕ) : ℝ := π / 3 * i / k

theorem θ_mem {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) : θ k i ∈ Set.Icc 0 (π / 3) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi
  unfold θ
  constructor
  · positivity
  · rw [div_le_iff₀ hk']; nlinarith [Real.pi_pos]

theorem θ_inj {k i j : ℕ} (hk : 1 ≤ k) (h : θ k i = θ k j) : i = j := by
  have hk' : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  unfold θ at h
  field_simp at h
  have : (i : ℝ) = j := by nlinarith [Real.pi_pos]
  exact_mod_cast this

/-- La configuración: el centro `0` y `k + 1` puntos de un arco de 60° de radio 1. Tiene
`k + 2` puntos, diámetro 1 y al menos `k + 2` pares a distancia 1. -/
theorem construccion (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Finset (Space 2), Configuration 2 (k + 2) A ∧ k + 2 ≤ pairCount A := by
  classical
  set P := (Finset.range (k + 1)).image fun i => Q (θ k i) with hP
  set A := insert (0 : Space 2) P with hA
  have memP : ∀ x ∈ P, ∃ i, i ≤ k ∧ x = Q (θ k i) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩
  have QP : ∀ i ≤ k, Q (θ k i) ∈ P := fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  have injQ : ∀ i ≤ k, ∀ j ≤ k, Q (θ k i) = Q (θ k j) → i = j := fun i hi j hj h =>
    θ_inj hk (Q_inj (θ_mem hk hi) (θ_mem hk hj) h)
  have h0P : (0 : Space 2) ∉ P := by
    intro h; obtain ⟨i, -, hi⟩ := memP 0 h; exact Q_ne_zero _ hi.symm
  have hall : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1 := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · simp
    · obtain ⟨j, -, rfl⟩ := memP y hy; rw [dist_comm, dist_Q_zero]
    · obtain ⟨i, -, rfl⟩ := memP x hx; rw [dist_Q_zero]
    · obtain ⟨i, hi, rfl⟩ := memP x hx; obtain ⟨j, hj, rfl⟩ := memP y hy
      exact dist_Q_le (θ_mem hk hi) (θ_mem hk hj)
  have hcard : A.card = k + 2 := by
    rw [hA, Finset.card_insert_of_notMem h0P, hP, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact injQ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h
  have h00 : Q (θ k 0) ∈ A := Finset.mem_insert_of_mem (QP 0 (Nat.zero_le _))
  have hdiam : Metric.diam (A : Set (Space 2)) = 1 := by
    apply le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one hall)
    rw [← dist_Q_zero (θ k 0)]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded h00 (Finset.mem_insert_self _ _)
  refine ⟨A, ⟨hcard, hdiam⟩, ?_⟩
  -- Los pares: `{0, Q (θ i)}` para `i ≤ k` y `{Q (θ 0), Q (θ k)}`.
  set S := ((Finset.range (k + 1)).image fun i => ({0, Q (θ k i)} : Finset (Space 2))) ∪
    {{Q (θ k 0), Q (θ k k)}} with hS
  have hθ0 : θ k 0 = 0 := by simp [θ]
  have hθk : θ k k = π / 3 := by
    unfold θ; field_simp
  have hne : Q (θ k 0) ≠ Q (θ k k) := by
    intro h; have := injQ 0 (Nat.zero_le _) k le_rfl h; omega
  have hSsub : S ⊆ unitPairs A := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [pair_mem_iff (Q_ne_zero _).symm]
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (QP i hi'),
        by rw [dist_comm, dist_Q_zero]⟩
    · rw [Finset.mem_singleton.mp hp, pair_mem_iff hne]
      exact ⟨h00, Finset.mem_insert_of_mem (QP k le_rfl), by rw [hθ0, hθk]; exact dist_Q_extremos⟩
  have hScard : S.card = k + 2 := by
    rw [hS, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_range,
      Finset.card_singleton]
    · intro i hi j hj h
      have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hm : Q (θ k i) ∈ ({0, Q (θ k j)} : Finset (Space 2)) := by
        have : Q (θ k i) ∈ ({0, Q (θ k i)} : Finset (Space 2)) := by simp
        simpa only [h] using this
      rcases Finset.mem_insert.mp hm with h1 | h1
      · exact absurd h1 (Q_ne_zero _)
      · exact injQ i hi' j hj' (Finset.mem_singleton.mp h1)
    · rw [Finset.disjoint_singleton_right]
      intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      have : (0 : Space 2) ∈ ({Q (θ k 0), Q (θ k k)} : Finset (Space 2)) := by
        rw [← hi]; simp
      rcases Finset.mem_insert.mp this with h1 | h1
      · exact Q_ne_zero _ h1.symm
      · exact Q_ne_zero _ (Finset.mem_singleton.mp h1).symm
  rw [← hScard]
  exact Finset.card_le_card hSsub

end Aportes.Diam223

namespace Erdos223

open Aportes.Diam223

/--
For $n \geq 3$, the maximum number of diameter pairs among $n$ points in the plane
is $n$. This result is attributed to Erdős in [Sw07, §1.2]. The restriction excludes
$n = 2$, where there is only one pair.
-/
theorem erdos_223.variants.planar :
    ∀ n : ℕ, 3 ≤ n → extremal 2 n = n := by
  intro n hn
  rw [extremal_eq_iff (by norm_num) (by omega)]
  have ub : ∀ A : Finset (Space 2), Configuration 2 n A → pairCount A ≤ n := by
    intro A hA
    have h := pairCount_le_card A fun x hx y hy => by
      rw [← hA.2]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
    rwa [hA.1] at h
  obtain ⟨A, hA, hlow⟩ := construccion (n - 2) (by omega)
  rw [show n - 2 + 2 = n by omega] at hA hlow
  exact ⟨⟨A, hA, le_antisymm (ub A hA) hlow⟩, ub⟩

end Erdos223

end

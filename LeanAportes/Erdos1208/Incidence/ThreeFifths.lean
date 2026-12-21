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

public import LeanAportes.Erdos1208.Incidence.Cells

@[expose] public section

/-! # The exponent `3/5, 4/5` from polynomial partitions

If every degree `D ≥ 1` admits a nonzero polynomial of degree at most `D` whose complement has at
most `18 D²` cells with at most `C₁ |P| / D²` points each, then
`I(P, C) ≤ (30 + 7 C₁) (|P|^{3/5} |C|^{4/5} + |P| + |C|)`. The degree is `D = ⌈|P|^{3/5} / |C|^{1/5}⌉`;
the exponents are handled through `u = |P|^{1/15}` and `v = |C|^{1/15}`. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset Real

theorem rpow_fifteenth (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 15 : ℝ)) ^ 15 = x := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num

theorem rpow_eq_pow_fifteenth (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ ((k : ℝ) / 15) = (x ^ (1 / 15 : ℝ)) ^ k := by
  rw [← rpow_natCast (x ^ (1 / 15 : ℝ)), ← rpow_mul hx]; congr 1; ring

theorem pow_le_pow_of_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : k ≠ 0)
    (h : a ^ k ≤ b ^ k) : a ≤ b := (pow_le_pow_iff_left₀ ha hb hk).mp h

theorem incidences_three_fifths_of_partition {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (P : Finset Point)
    (C : Finset (Point × ℝ)) (hC : ∀ c ∈ C, 0 < c.2)
    (hpart : ∀ D : ℕ, 1 ≤ D → ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧
      ((cells P F).card : ℝ) ≤ 18 * (D : ℝ) ^ 2 ∧
      ∀ K ∈ cells P F, ((pCell P F K).card : ℝ) ≤ C₁ * P.card / (D : ℝ) ^ 2) :
    (incidences P C : ℝ) ≤ (30 + 7 * C₁) *
      ((P.card : ℝ) ^ (3 / 5 : ℝ) * (C.card : ℝ) ^ (4 / 5 : ℝ) + P.card + C.card) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (P.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (C.card : ℝ) := ⟨_, rfl⟩
  rw [← hm, ← hn]
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  have hK : (1 : ℝ) ≤ 30 + 7 * C₁ := by linarith
  have hmain0 : 0 ≤ m ^ (3 / 5 : ℝ) * n ^ (4 / 5 : ℝ) := by positivity
  -- case: few points
  by_cases h1 : m ^ 3 ≤ n
  · have hk := kst P C
    rw [← hm, ← hn] at hk
    have hm3 : m ≤ n ^ (1 / 3 : ℝ) := by
      have := rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← rpow_natCast, ← rpow_mul hm0, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
        rpow_one] at this
    have : n ^ (2 / 3 : ℝ) * m ≤ n := by
      calc n ^ (2 / 3 : ℝ) * m ≤ n ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hm3 (by positivity)
        _ = n := by rw [← rpow_add' hn0 (by norm_num)]; norm_num
    nlinarith
  push Not at h1
  -- case: many points
  by_cases h2 : n ^ 2 < m
  · have := incidences_le_points_add P C
    rw [← hm, ← hn] at this
    nlinarith
  push Not at h2
  -- main case
  have hmpos : 0 < m := by
    by_contra h
    have : m = 0 := le_antisymm (not_lt.mp h) hm0
    rw [this] at h1
    norm_num at h1
    linarith
  have hnpos : 0 < n := by
    by_contra h
    have : n = 0 := le_antisymm (not_lt.mp h) hn0
    rw [this] at h2
    norm_num at h2
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m ^ (1 / 15 : ℝ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = n ^ (1 / 15 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ rpow_pos_of_pos hmpos _
  have hv0 : 0 < v := hv ▸ rpow_pos_of_pos hnpos _
  have hmu : m = u ^ 15 := by rw [hu]; exact (rpow_fifteenth m hm0).symm
  have hnv : n = v ^ 15 := by rw [hv]; exact (rpow_fifteenth n hn0).symm
  have hmain : m ^ (3 / 5 : ℝ) * n ^ (4 / 5 : ℝ) = u ^ 9 * v ^ 12 := by
    rw [show (3 / 5 : ℝ) = ((9 : ℕ) : ℝ) / 15 by norm_num, show (4 / 5 : ℝ) = ((12 : ℕ) : ℝ) / 15 by
      norm_num, rpow_eq_pow_fifteenth m hm0, rpow_eq_pow_fifteenth n hn0, ← hu, ← hv]
  have hvu : v ≤ u ^ 3 := by
    refine pow_le_pow_of_pow_le hv0.le (by positivity) (k := 15) (by norm_num) ?_
    rw [← hnv, ← pow_mul, show 3 * 15 = 15 * 3 by norm_num, pow_mul, ← hmu]
    exact h1.le
  have huv : u ≤ v ^ 2 := by
    refine pow_le_pow_of_pow_le hu0.le (by positivity) (k := 15) (by norm_num) ?_
    rw [← hmu, ← pow_mul, show 2 * 15 = 15 * 2 by norm_num, pow_mul, ← hnv]
    exact h2
  -- the degree
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / v ^ 3 := ⟨_, rfl⟩
  have hδ1 : 1 ≤ δ := by
    rw [hδ, le_div_iff₀ (by positivity), one_mul]
    calc v ^ 3 ≤ (u ^ 3) ^ 3 := pow_le_pow_left₀ hv0.le hvu 3
      _ = u ^ 9 := by ring
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈δ⌉₊ := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hDR1 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hδD : δ ≤ D := hD ▸ Nat.le_ceil δ
  have hDδ : (D : ℝ) ≤ 2 * δ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ δ by linarith)
    rw [← hD] at this
    linarith
  obtain ⟨F, hF0, hFD, hN, hA⟩ := hpart D hD1
  have hb := incidences_le_of_partition hF0 hFD hC (A := C₁ * (P.card : ℝ) / (D : ℝ) ^ 2)
    (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)) hN hA
  rw [← hm, ← hn] at hb
  -- the terms
  have hT2 : (D : ℝ) ^ 2 ≤ 4 * (u ^ 9 * v ^ 12) := by
    have : (D : ℝ) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith
    have hδ2 : δ ^ 2 ≤ u ^ 9 * v ^ 12 := by
      rw [hδ, div_pow, div_le_iff₀ (by positivity)]
      have : u ^ 9 ≤ (v ^ 2) ^ 9 := pow_le_pow_left₀ hu0.le huv 9
      calc (u ^ 9) ^ 2 = u ^ 9 * u ^ 9 := by ring
        _ ≤ u ^ 9 * (v ^ 2) ^ 9 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = u ^ 9 * v ^ 12 * (v ^ 3) ^ 2 := by ring
    linarith
  have hT3 : n * (2 * D + 1) + 2 * (n * (2 * D + 2)) ≤ 22 * (u ^ 9 * v ^ 12) := by
    have h11 : n * (2 * D + 1) + 2 * (n * (2 * D + 2)) ≤ 11 * (n * D) := by nlinarith
    have hnD : n * D ≤ 2 * (u ^ 9 * v ^ 12) := by
      calc n * D ≤ n * (2 * δ) := mul_le_mul_of_nonneg_left hDδ hn0
        _ = 2 * (u ^ 9 * v ^ 12) := by
            rw [hnv, hδ]; field_simp
    linarith
  have hT4 : C₁ * m / (D : ℝ) ^ 2 * (18 * (D : ℝ) ^ 2) ^ (1 / 3 : ℝ) *
      (n * (2 * D + 2)) ^ (2 / 3 : ℝ) ≤ 7 * C₁ * (u ^ 9 * v ^ 12) := by
    set Y := (18 * (D : ℝ) ^ 2) ^ (1 / 3 : ℝ) * (n * (2 * D + 2)) ^ (2 / 3 : ℝ) with hY
    set Z := 7 * v ^ 12 * (D : ℝ) ^ 2 / u ^ 6 with hZ
    have hY0 : 0 ≤ Y := by positivity
    have hZ0 : 0 ≤ Z := by positivity
    have hY3 : Y ^ 3 = 18 * (D : ℝ) ^ 2 * (n * (2 * D + 2)) ^ 2 := by
      rw [hY, mul_pow, ← rpow_natCast, ← rpow_natCast ((n * (2 * D + 2)) ^ (2 / 3 : ℝ)),
        ← rpow_mul (by positivity), ← rpow_mul (by positivity)]
      norm_num
    have hYZ : Y ≤ Z := by
      refine pow_le_pow_of_pow_le hY0 hZ0 (k := 3) (by norm_num) ?_
      rw [hY3, hZ, div_pow]
      rw [le_div_iff₀ (by positivity)]
      have h4 : (2 * (D : ℝ) + 2) ≤ 4 * D := by linarith
      have hD2 : u ^ 18 ≤ v ^ 6 * (D : ℝ) ^ 2 := by
        have : δ ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hδD 2
        rw [hδ, div_pow, div_le_iff₀ (by positivity)] at this
        calc u ^ 18 = (u ^ 9) ^ 2 := by ring
          _ ≤ (D : ℝ) ^ 2 * (v ^ 3) ^ 2 := this
          _ = v ^ 6 * (D : ℝ) ^ 2 := by ring
      have hlhs : 18 * (D : ℝ) ^ 2 * (n * (2 * D + 2)) ^ 2 ≤ 288 * n ^ 2 * (D : ℝ) ^ 4 := by
        have : (n * (2 * D + 2)) ^ 2 ≤ (n * (4 * D)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h4 hn0) 2
        nlinarith
      calc 18 * (D : ℝ) ^ 2 * (n * (2 * D + 2)) ^ 2 * (u ^ 6) ^ 3
          ≤ 288 * n ^ 2 * (D : ℝ) ^ 4 * (u ^ 6) ^ 3 :=
            mul_le_mul_of_nonneg_right hlhs (by positivity)
        _ = 288 * v ^ 30 * (D : ℝ) ^ 4 * u ^ 18 := by rw [hnv]; ring
        _ ≤ 288 * v ^ 30 * (D : ℝ) ^ 4 * (v ^ 6 * (D : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hD2 (by positivity)
        _ ≤ (7 * v ^ 12 * (D : ℝ) ^ 2) ^ 3 := by
            have : 0 ≤ v ^ 36 * (D : ℝ) ^ 6 := by positivity
            have e1 : 288 * v ^ 30 * (D : ℝ) ^ 4 * (v ^ 6 * (D : ℝ) ^ 2) = 288 * (v ^ 36 * (D : ℝ) ^ 6) :=
              by ring
            have e2 : (7 * v ^ 12 * (D : ℝ) ^ 2) ^ 3 = 343 * (v ^ 36 * (D : ℝ) ^ 6) := by ring
            rw [e1, e2]
            linarith
    have hA0 : 0 ≤ C₁ * m / (D : ℝ) ^ 2 := div_nonneg (mul_nonneg (by linarith) hm0) (by positivity)
    calc C₁ * m / (D : ℝ) ^ 2 * (18 * (D : ℝ) ^ 2) ^ (1 / 3 : ℝ) * (n * (2 * D + 2)) ^ (2 / 3 : ℝ)
        = C₁ * m / (D : ℝ) ^ 2 * Y := by rw [hY]; ring
      _ ≤ C₁ * m / (D : ℝ) ^ 2 * Z := mul_le_mul_of_nonneg_left hYZ hA0
      _ = 7 * C₁ * (u ^ 9 * v ^ 12) := by
          rw [hZ, hmu]
          have : (D : ℝ) ≠ 0 := by positivity
          field_simp
  rw [hmain]
  have : (incidences P C : ℝ) ≤ m + 4 * (u ^ 9 * v ^ 12) + 22 * (u ^ 9 * v ^ 12) +
      7 * C₁ * (u ^ 9 * v ^ 12) := by linarith
  have hm1 : 0 ≤ u ^ 9 * v ^ 12 := by positivity
  have hC0 : (0 : ℝ) ≤ C₁ := by linarith
  have e : (30 + 7 * C₁) * (u ^ 9 * v ^ 12 + m + n) = 30 * (u ^ 9 * v ^ 12) + 30 * m + 30 * n +
      7 * (C₁ * (u ^ 9 * v ^ 12)) + 7 * (C₁ * m) + 7 * (C₁ * n) := by ring
  have e' : 7 * C₁ * (u ^ 9 * v ^ 12) = 7 * (C₁ * (u ^ 9 * v ^ 12)) := by ring
  rw [e]
  rw [e'] at this
  have := mul_nonneg hC0 hm0
  have := mul_nonneg hC0 hn0
  linarith

end LeanAportes.Erdos1208.Incidence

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

/-! # The one-vertex inequality

Abstract form of Claims 3 to 5 of Verstraete and Wilson (arXiv:2409.19908): given, for each edge `e`
through the vertex, the total weights `W0 e` (vertex out) and `W1 e` (vertex in) and the weighted
statistic `Q e`, with `W0 e ≤ 4 W1 e` and `W0 e - W1 e ≤ r Q e`, the conditional expectation of the vertex
statistic is at least `log D / (16 r)`. -/

namespace LeanAportes.VerstraeteWilson

open Finset Real

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * sqrt x := by
  have hs : 0 < sqrt x := sqrt_pos.mpr hx
  have h1 := log_le_sub_one_of_pos hs
  rw [log_sqrt hx.le] at h1
  linarith

theorem tower {ι : Type*} [DecidableEq ι] (E : Finset ι) (W0 W1 Q : ι → ℝ) {r D : ℝ} (hr : 1 ≤ r) (hD : 1 < D)
    (hW0 : ∀ e ∈ E, 0 < W0 e) (hW1 : ∀ e ∈ E, 0 < W1 e) (hW01 : ∀ e ∈ E, W0 e ≤ 4 * W1 e)
    (hQ : ∀ e ∈ E, 0 ≤ Q e) (hsub : ∀ e ∈ E, W0 e - W1 e ≤ r * Q e) :
    log D / (16 * r) * (∏ e ∈ E, W0 e + ∏ e ∈ E, W1 e) ≤
      D * ∏ e ∈ E, W1 e + ∑ e ∈ E, Q e * ∏ e' ∈ E.erase e, W0 e' := by
  set P0 := ∏ e ∈ E, W0 e with hP0
  set P1 := ∏ e ∈ E, W1 e with hP1
  set R := ∑ e ∈ E, Q e / W0 e with hR
  set μ := log D / (16 * r) with hμ
  have hP0pos : 0 < P0 := Finset.prod_pos hW0
  have hP1pos : 0 < P1 := Finset.prod_pos hW1
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun e he => div_nonneg (hQ e he) (hW0 e he).le
  have hsumQ : ∑ e ∈ E, Q e * ∏ e' ∈ E.erase e, W0 e' = P0 * R := by
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have h := Finset.mul_prod_erase E W0 he
    have hne : W0 e ≠ 0 := (hW0 e he).ne'
    rw [hP0, ← h]
    field_simp
  have hlogD : 0 < log D := log_pos hD
  have hr0 : 0 < r := by linarith
  have hμpos : 0 < μ := by rw [hμ]; positivity
  -- `log (P0 / P1) ≤ 4 r R`
  have hlog : log P0 - log P1 ≤ 4 * r * R := by
    rw [hP0, hP1, log_prod (fun e he => (hW0 e he).ne'), log_prod (fun e he => (hW1 e he).ne'),
      ← Finset.sum_sub_distrib, hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have h0 := hW0 e he
    have h1 := hW1 e he
    have hq := hQ e he
    have hl : log (W0 e) - log (W1 e) ≤ W0 e / W1 e - 1 := by
      rw [← log_div h0.ne' h1.ne']
      exact log_le_sub_one_of_pos (div_pos h0 h1)
    have h2 : W0 e / W1 e - 1 ≤ r * Q e / W1 e := by
      rw [div_sub_one h1.ne']
      exact div_le_div_of_nonneg_right (hsub e he) h1.le
    have h3 : r * Q e / W1 e ≤ 4 * r * (Q e / W0 e) := by
      rw [div_le_iff₀ h1]
      have : 4 * r * (Q e / W0 e) * W1 e = r * Q e * (4 * W1 e / W0 e) := by
        field_simp
      rw [this]
      have h4 : 1 ≤ 4 * W1 e / W0 e := by
        rw [le_div_iff₀ h0]; linarith [hW01 e he]
      have h5 : 0 ≤ r * Q e := by positivity
      nlinarith
    linarith
  rw [hsumQ]
  by_cases hA : μ * (P0 + P1) ≤ D * P1
  · have : 0 ≤ P0 * R := mul_nonneg hP0pos.le hR0
    linarith
  · push Not at hA
    -- `μ < D / 16`
    have hμD : μ < D / 16 := by
      have h1 : log D < D := by have := log_le_sub_one_of_pos (by linarith : 0 < D); linarith
      rw [hμ, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hP10 : P1 < P0 := by nlinarith
    -- `D / (2 μ) ≤ P0 / P1`
    have hratio : D / (2 * μ) ≤ P0 / P1 := by
      rw [div_le_div_iff₀ (by positivity) hP1pos]
      nlinarith
    -- `log (2 μ) ≤ log D / 2`
    have hsq : 2 * μ ≤ sqrt D := by
      have h1 := log_le_two_sqrt (by linarith : 0 < D)
      have hs : 0 ≤ sqrt D := sqrt_nonneg D
      rw [hμ]
      have : log D / (16 * r) ≤ log D / 16 := by
        apply div_le_div_of_nonneg_left hlogD.le (by norm_num); linarith
      linarith
    have hl2 : log (2 * μ) ≤ log D / 2 := by
      have := log_le_log (by positivity) hsq
      rwa [log_sqrt (by linarith)] at this
    have hlogratio : log D / 2 ≤ log P0 - log P1 := by
      have h1 : log (D / (2 * μ)) ≤ log (P0 / P1) := log_le_log (by positivity) hratio
      rw [log_div (by positivity) (by positivity), log_div hP0pos.ne' hP1pos.ne'] at h1
      linarith
    have hRge : 2 * μ ≤ R := by
      have h8 : log D ≤ 8 * r * R := by linarith [hlogratio.trans hlog]
      rw [hμ, show 2 * (log D / (16 * r)) = log D / (8 * r) by field_simp; ring,
        div_le_iff₀ (by positivity)]
      linarith
    have : μ * (P0 + P1) ≤ P0 * R := by nlinarith
    have : 0 ≤ D * P1 := by positivity
    linarith

end LeanAportes.VerstraeteWilson

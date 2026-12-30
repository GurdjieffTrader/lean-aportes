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

/-! Counting the records of the entropy compression argument. A record entry is either empty or a
word of even length `2j`, with `2 ≤ j ≤ N`, over an alphabet of `D` letters. Among the sequences of
`t` entries whose lengths add up to at most `t`, there are at most `(2D)^t`. The proof weights an
entry of length `n` by `y^n`, with `y = τ / D` and `τ = (√5 - 1)/2`, for which
`1 + Σ_{j ≥ 2} τ^(2j) = 2τ`. -/

namespace AcyclicIndex

open Finset

/-- A record entry: nothing, or a word of length `2j` with `2 ≤ j ≤ N` over `Fin D`. -/
abbrev Entry (D N : ℕ) := Option (Σ j : {j // j ∈ Finset.Icc 2 N}, Fin (2 * j.1) → Fin D)

/-- The length of an entry. -/
def Entry.len {D N : ℕ} : Entry D N → ℕ
  | none => 0
  | some x => 2 * x.1.1

/-- The golden ratio conjugate, `τ² = 1 - τ`. -/
noncomputable def τ : ℝ := (Real.sqrt 5 - 1) / 2

lemma one_lt_sqrt_five : 1 < Real.sqrt 5 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma τ_pos : 0 < τ := by
  have := one_lt_sqrt_five; unfold τ; linarith

lemma τ_lt_one : τ < 1 := by
  have := sqrt_five_lt_three; unfold τ; linarith

lemma τ_sq : τ ^ 2 = 1 - τ := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold τ; nlinarith [h]

/-- `Σ_{2 ≤ j ≤ N} τ^(2j) ≤ τ³`. -/
lemma sum_tau_le (N : ℕ) : ∑ j ∈ Finset.Icc 2 N, τ ^ (2 * j) ≤ τ ^ 3 := by
  have hq0 : 0 ≤ τ ^ 2 := by positivity
  have hq1 : τ ^ 2 < 1 := by have := τ_pos; have := τ_lt_one; nlinarith
  have hI : Finset.Icc 2 N = Finset.Ico 2 (N + 1) := by
    ext j; simp
  rw [hI]
  rcases le_or_gt 2 (N + 1) with h | h
  swap
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; exact pow_nonneg τ_pos.le 3
  simp_rw [pow_mul]
  rw [geom_sum_Ico (by linarith) h]
  have hpos : 0 ≤ (τ ^ 2) ^ (N + 1) := by positivity
  have hden : τ ^ 2 - 1 = -τ := by rw [τ_sq]; ring
  rw [hden, div_neg, ← neg_div, neg_sub]
  have hτ := τ_pos
  rw [div_le_iff₀ hτ]
  have : (τ ^ 2) ^ 2 = τ ^ 3 * τ := by ring
  nlinarith

/-- The weight of an entry. -/
noncomputable def weight {D N : ℕ} (y : ℝ) (r : Entry D N) : ℝ := y ^ r.len

lemma sum_weight {D N : ℕ} (hD : 0 < D) :
    ∑ r : Entry D N, weight (τ / D) r ≤ 2 * τ := by
  rw [Fintype.sum_option]
  simp only [weight, Entry.len, pow_zero]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have key : ∀ j : {j // j ∈ Finset.Icc 2 N}, ((D ^ (2 * j.1) : ℕ) : ℝ) * (τ / D) ^ (2 * j.1) =
      τ ^ (2 * j.1) := by
    intro j
    rw [div_pow]; push_cast; field_simp
  simp_rw [key]
  have := sum_tau_le N
  rw [Finset.sum_coe_sort (Finset.Icc 2 N) (fun j => τ ^ (2 * j))]
  have h3 : 1 + τ ^ 3 = 2 * τ := by
    have := τ_sq
    have : τ ^ 3 = τ * τ ^ 2 := by ring
    nlinarith
  linarith

/-- At most `(2D)^t` sequences of `t` entries have total length at most `t`. -/
theorem card_records_le (D N t : ℕ) (hD : 0 < D) :
    (((Finset.univ : Finset (Fin t → Entry D N)).filter
      (fun r => ∑ i, (r i).len ≤ t)).card : ℝ) ≤ (2 * D) ^ t := by
  set y : ℝ := τ / D
  have hy0 : 0 < y := div_pos τ_pos (by exact_mod_cast hD)
  have hy1 : y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hD)]
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith [τ_lt_one]
  set S := (Finset.univ : Finset (Fin t → Entry D N)).filter (fun r => ∑ i, (r i).len ≤ t)
  have h1 : (S.card : ℝ) * y ^ t ≤ ∑ r ∈ S, ∏ i, weight y (r i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro r hr
    simp only [S, Finset.mem_filter] at hr
    simp only [weight, Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hy0.le hy1 hr.2
  have h2 : ∑ r ∈ S, ∏ i, weight y (r i) ≤ ∑ r : Fin t → Entry D N, ∏ i, weight y (r i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg hy0.le _)
  have h3 : ∑ r : Fin t → Entry D N, ∏ i, weight y (r i) = (∑ e : Entry D N, weight y e) ^ t := by
    rw [← Fintype.prod_sum (fun (_ : Fin t) (e : Entry D N) => weight y e)]
    simp
  have h4 : (∑ e : Entry D N, weight y e) ^ t ≤ (2 * τ) ^ t :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg hy0.le _) (sum_weight hD) t
  have h5 : (S.card : ℝ) * y ^ t ≤ (2 * τ) ^ t := by linarith [h3 ▸ h2]
  have hyt : 0 < y ^ t := pow_pos hy0 t
  have : (2 * τ) ^ t = (2 * D) ^ t * y ^ t := by
    rw [← mul_pow]; congr 1
    simp only [y]; field_simp
  rw [this] at h5
  exact le_of_mul_le_mul_right h5 hyt

end AcyclicIndex

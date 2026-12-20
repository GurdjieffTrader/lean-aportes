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

/-! # Edge weights for the Verstraete–Wilson measure

For `r ≥ 1` and `δ ≥ 0`, an edge meeting the random set in `j` vertices contributes the factor
`phi r δ j = exp (-gW r δ j)` for `j ≤ r` and `0` for `j > r`, and the vertex statistic of a vertex outside
the set gets `psi r δ j` from that edge. With `k = r - i`,
`gW r δ j = ∑_{k=2}^{r} (r-k+1) δ^(r-k+1) C(j,k)` and `psi r δ j = ∑_{k=1}^{r} δ^(r-k) C(j,k)`, as in
Verstraete and Wilson (arXiv:2409.19908, §3), written edge by edge. -/

namespace LeanAportes.VerstraeteWilson

open Finset Real

noncomputable def gW (r : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (r - 1), ((i : ℝ) + 1) * δ ^ (i + 1) * (j.choose (r - i) : ℝ)

noncomputable def phi (r : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ r then exp (-gW r δ j) else 0

noncomputable def psi (r : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range r, δ ^ i * (j.choose (r - i) : ℝ)

variable {r : ℕ} {δ : ℝ}

theorem gW_nonneg (hδ : 0 ≤ δ) (j : ℕ) : 0 ≤ gW r δ j := by
  unfold gW
  exact Finset.sum_nonneg fun i _ => by positivity

theorem gW_mono (hδ : 0 ≤ δ) {j k : ℕ} (h : j ≤ k) : gW r δ j ≤ gW r δ k := by
  unfold gW
  refine Finset.sum_le_sum fun i _ => ?_
  have hc : (j.choose (r - i) : ℝ) ≤ (k.choose (r - i) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (r - i) h
  have h0 : 0 ≤ ((i : ℝ) + 1) * δ ^ (i + 1) := by positivity
  exact mul_le_mul_of_nonneg_left hc h0

theorem gW_of_le_one {j : ℕ} (hj : j ≤ 1) : gW r δ j = 0 := by
  unfold gW
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < r - 1 := Finset.mem_range.mp hi
  have : j.choose (r - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [this]

theorem phi_nonneg (j : ℕ) : 0 ≤ phi r δ j := by
  unfold phi
  split_ifs
  · exact (exp_pos _).le
  · exact le_rfl

theorem phi_pos {j : ℕ} (hj : j ≤ r) : 0 < phi r δ j := by
  simp [phi, hj, exp_pos]

theorem phi_le_one (hδ : 0 ≤ δ) (j : ℕ) : phi r δ j ≤ 1 := by
  unfold phi
  split_ifs
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (gW_nonneg hδ j))
  · exact zero_le_one

theorem phi_zero : phi r δ 0 = 1 := by
  simp [phi, gW_of_le_one (r := r) (δ := δ) (zero_le_one)]

theorem phi_one (hr : 1 ≤ r) : phi r δ 1 = 1 := by
  simp [phi, hr, gW_of_le_one (r := r) (δ := δ) (le_refl 1)]

theorem phi_of_lt {j : ℕ} (hj : r < j) : phi r δ j = 0 := by
  simp [phi, not_le.mpr hj]

theorem phi_succ_le (hδ : 0 ≤ δ) (j : ℕ) : phi r δ (j + 1) ≤ phi r δ j := by
  by_cases h : j + 1 ≤ r
  · have hj : j ≤ r := by omega
    simp only [phi, h, hj, if_true]
    exact exp_le_exp.mpr (neg_le_neg (gW_mono hδ (Nat.le_succ j)))
  · rw [phi_of_lt (by omega)]
    exact phi_nonneg j

theorem phi_anti (hδ : 0 ≤ δ) {j k : ℕ} (h : j ≤ k) : phi r δ k ≤ phi r δ j := by
  have : Antitone (phi r δ) := antitone_nat_of_succ_le (phi_succ_le hδ)
  exact this h

theorem psi_nonneg (hδ : 0 ≤ δ) (j : ℕ) : 0 ≤ psi r δ j := by
  unfold psi
  exact Finset.sum_nonneg fun i _ => by positivity

theorem one_le_psi_self (hr : 1 ≤ r) (hδ : 0 ≤ δ) : 1 ≤ psi r δ r := by
  unfold psi
  have h0 : (0 : ℕ) ∈ range r := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (f := fun i => δ ^ i * (r.choose (r - i) : ℝ))
    (fun i _ => by positivity) h0
  simpa using this

theorem gW_self_le (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : gW r δ r ≤ (r : ℝ) ^ 2 * 2 ^ r * δ := by
  unfold gW
  have hterm : ∀ i ∈ range (r - 1),
      ((i : ℝ) + 1) * δ ^ (i + 1) * (r.choose (r - i) : ℝ) ≤ (r : ℝ) * 2 ^ r * δ := by
    intro i hi
    have hi' : i < r - 1 := Finset.mem_range.mp hi
    have h1 : (i : ℝ) + 1 ≤ r := by
      have : i + 1 ≤ r := by omega
      exact_mod_cast this
    have h2 : δ ^ (i + 1) ≤ δ := by
      simpa using pow_le_pow_of_le_one hδ hδ1 (Nat.succ_le_succ (Nat.zero_le i))
    have h3 : (r.choose (r - i) : ℝ) ≤ 2 ^ r := by
      exact_mod_cast Nat.choose_le_two_pow r (r - i)
    have h4 : 0 ≤ δ ^ (i + 1) := by positivity
    have h5 : (0 : ℝ) ≤ (r.choose (r - i) : ℝ) := by positivity
    calc ((i : ℝ) + 1) * δ ^ (i + 1) * (r.choose (r - i) : ℝ)
        ≤ (r : ℝ) * δ * 2 ^ r := by
          apply mul_le_mul (mul_le_mul h1 h2 h4 (by positivity)) h3 h5 (by positivity)
      _ = (r : ℝ) * 2 ^ r * δ := by ring
  calc ∑ i ∈ range (r - 1), ((i : ℝ) + 1) * δ ^ (i + 1) * (r.choose (r - i) : ℝ)
      ≤ ∑ _i ∈ range (r - 1), (r : ℝ) * 2 ^ r * δ := Finset.sum_le_sum hterm
    _ = ((r - 1 : ℕ) : ℝ) * ((r : ℝ) * 2 ^ r * δ) := by simp
    _ ≤ (r : ℝ) * ((r : ℝ) * 2 ^ r * δ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le r 1
    _ = (r : ℝ) ^ 2 * 2 ^ r * δ := by ring

theorem half_le_phi_self (hr : 1 ≤ r) (hδ : 0 ≤ δ) (hsmall : (r : ℝ) ^ 2 * 2 ^ r * δ ≤ 1 / 2) :
    1 / 2 ≤ phi r δ r := by
  have hδ1 : δ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * 2 ^ r := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h2 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  have hg := gW_self_le (r := r) hδ hδ1
  simp only [phi, le_refl, if_true]
  have := add_one_le_exp (-gW r δ r)
  linarith

theorem psi_zero (hr : 1 ≤ r) : psi r δ 0 = 0 := by
  unfold psi
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < r := Finset.mem_range.mp hi
  have : (0 : ℕ).choose (r - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [this]

/-- Increment of the exponent: `gW (j+1) - gW j ≤ r · psi j`. -/
theorem gW_succ_sub_le (hr : 1 ≤ r) (hδ : 0 ≤ δ) (j : ℕ) :
    gW r δ (j + 1) - gW r δ j ≤ r * psi r δ j := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have h1 : gW (s + 1) δ (j + 1) - gW (s + 1) δ j =
      ∑ i ∈ range s, ((i : ℝ) + 1) * δ ^ (i + 1) * (j.choose (s - i) : ℝ) := by
    rw [gW, gW, ← Finset.sum_sub_distrib]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < s := Finset.mem_range.mp hi
    have hk : s + 1 - i = (s - i) + 1 := by omega
    rw [hk, Nat.choose_succ_succ', Nat.cast_add]
    ring
  have h2 : psi (s + 1) δ j =
      ∑ i ∈ range s, δ ^ (i + 1) * (j.choose (s - i) : ℝ) + (j.choose (s + 1) : ℝ) := by
    rw [psi, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : s + 1 - (i + 1) = s - i := by omega
      rw [this]
    · simp
  rw [h1, h2]
  have h3 : ∀ i ∈ range s, ((i : ℝ) + 1) * δ ^ (i + 1) * (j.choose (s - i) : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) * (δ ^ (i + 1) * (j.choose (s - i) : ℝ)) := by
    intro i hi
    have hi' : i < s := Finset.mem_range.mp hi
    have h4 : (i : ℝ) + 1 ≤ ((s + 1 : ℕ) : ℝ) := by
      have : i + 1 ≤ s + 1 := by omega
      exact_mod_cast this
    have h5 : 0 ≤ δ ^ (i + 1) * (j.choose (s - i) : ℝ) := by positivity
    calc ((i : ℝ) + 1) * δ ^ (i + 1) * (j.choose (s - i) : ℝ)
        = ((i : ℝ) + 1) * (δ ^ (i + 1) * (j.choose (s - i) : ℝ)) := by ring
      _ ≤ ((s + 1 : ℕ) : ℝ) * (δ ^ (i + 1) * (j.choose (s - i) : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 h5
  have h6 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum] at h6
  have h7 : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (j.choose (s + 1) : ℝ) := by positivity
  rw [mul_add]
  linarith

/-- The drop of the weight when one more vertex of the edge enters: `phi j - phi (j+1) ≤ r phi j psi j`. -/
theorem phi_sub_succ_le (hr : 1 ≤ r) (hδ : 0 ≤ δ) (j : ℕ) :
    phi r δ j - phi r δ (j + 1) ≤ r * phi r δ j * psi r δ j := by
  rcases lt_trichotomy (j + 1) (r + 1) with h | h | h
  · -- `j + 1 ≤ r`
    have hj1 : j + 1 ≤ r := by omega
    have hj : j ≤ r := by omega
    simp only [phi, hj1, hj, if_true]
    set t := gW r δ (j + 1) - gW r δ j with ht
    have hsplit : exp (-gW r δ (j + 1)) = exp (-gW r δ j) * exp (-t) := by
      rw [← exp_add]; congr 1; rw [ht]; ring
    have hle : 1 - exp (-t) ≤ t := by
      have := add_one_le_exp (-t); linarith
    have htle : t ≤ r * psi r δ j := gW_succ_sub_le hr hδ j
    have hpos : 0 ≤ exp (-gW r δ j) := (exp_pos _).le
    rw [hsplit]
    calc exp (-gW r δ j) - exp (-gW r δ j) * exp (-t) = exp (-gW r δ j) * (1 - exp (-t)) := by ring
      _ ≤ exp (-gW r δ j) * (r * psi r δ j) :=
          mul_le_mul_of_nonneg_left (hle.trans htle) hpos
      _ = r * exp (-gW r δ j) * psi r δ j := by ring
  · -- `j = r`
    have hj : j = r := by omega
    subst hj
    rw [phi_of_lt (Nat.lt_succ_self j)]
    have h1 := one_le_psi_self (r := j) hr hδ
    have h2 : (1 : ℝ) ≤ j := by exact_mod_cast hr
    have h3 := phi_nonneg (r := j) (δ := δ) j
    have h4 : 1 ≤ (j : ℝ) * psi j δ j := by nlinarith
    nlinarith
  · rw [phi_of_lt (by omega), phi_of_lt (by omega)]
    simp

/-- The pointwise bound of Claim 1, edge by edge:
`δ (r + 1 - j) psi j ≤ r δ^r j + gW j` for `j ≤ r + 1`. -/
theorem delta_mul_psi_le (hr : 1 ≤ r) (hδ : 0 ≤ δ) {j : ℕ} (hj : j ≤ r + 1) :
    δ * (((r : ℝ) + 1 - j) * psi r δ j) ≤ r * δ ^ r * j + gW r δ j := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hpsi : psi (s + 1) δ j =
      ∑ i ∈ range s, δ ^ i * (j.choose (s + 1 - i) : ℝ) + δ ^ s * j := by
    rw [psi, Finset.sum_range_succ]
    congr 1
    have : s + 1 - s = 1 := by omega
    rw [this, Nat.choose_one_right]
  have hg : gW (s + 1) δ j = ∑ i ∈ range s, ((i : ℝ) + 1) * δ ^ (i + 1) * (j.choose (s + 1 - i) : ℝ) := by
    rw [gW]; simp only [Nat.add_sub_cancel]
  rw [hpsi, hg]
  have hterm : ∀ i ∈ range s, δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * (δ ^ i * (j.choose (s + 1 - i) : ℝ))) ≤
      ((i : ℝ) + 1) * δ ^ (i + 1) * (j.choose (s + 1 - i) : ℝ) := by
    intro i hi
    have hi' : i < s := Finset.mem_range.mp hi
    by_cases hc : j < s + 1 - i
    · rw [Nat.choose_eq_zero_of_lt hc]; simp
    · have hji : (((s + 1 : ℕ) : ℝ) + 1 - j) ≤ (i : ℝ) + 1 := by
        have : s + 1 + 1 ≤ j + (i + 1) := by omega
        have : ((s + 1 + 1 : ℕ) : ℝ) ≤ ((j + (i + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this ⊢; linarith
      have h0 : 0 ≤ δ ^ (i + 1) * (j.choose (s + 1 - i) : ℝ) := by positivity
      calc δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * (δ ^ i * (j.choose (s + 1 - i) : ℝ)))
          = (((s + 1 : ℕ) : ℝ) + 1 - j) * (δ ^ (i + 1) * (j.choose (s + 1 - i) : ℝ)) := by ring
        _ ≤ ((i : ℝ) + 1) * (δ ^ (i + 1) * (j.choose (s + 1 - i) : ℝ)) :=
            mul_le_mul_of_nonneg_right hji h0
        _ = ((i : ℝ) + 1) * δ ^ (i + 1) * (j.choose (s + 1 - i) : ℝ) := by ring
  have hlast : δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * (δ ^ s * j)) ≤ ((s + 1 : ℕ) : ℝ) * δ ^ (s + 1) * j := by
    have hjj : (j : ℝ) ≤ (j : ℝ) * j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
        nlinarith
    have hds : 0 ≤ δ ^ (s + 1) := by positivity
    have : δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * (δ ^ s * j)) =
        δ ^ (s + 1) * ((((s + 1 : ℕ) : ℝ) + 1) * j - j * j) := by ring
    rw [this]
    have : ((s + 1 : ℕ) : ℝ) * δ ^ (s + 1) * j = δ ^ (s + 1) * (((s + 1 : ℕ) : ℝ) * j) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hds
    linarith
  calc δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) *
        (∑ i ∈ range s, δ ^ i * (j.choose (s + 1 - i) : ℝ) + δ ^ s * j))
      = δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * ∑ i ∈ range s, δ ^ i * (j.choose (s + 1 - i) : ℝ)) +
        δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * (δ ^ s * j)) := by ring
    _ ≤ _ := by
        have e1 : δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * ∑ i ∈ range s, δ ^ i * (j.choose (s + 1 - i) : ℝ)) =
            ∑ i ∈ range s, δ * ((((s + 1 : ℕ) : ℝ) + 1 - j) * (δ ^ i * (j.choose (s + 1 - i) : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [e1]
        linarith [Finset.sum_le_sum hterm]

end LeanAportes.VerstraeteWilson

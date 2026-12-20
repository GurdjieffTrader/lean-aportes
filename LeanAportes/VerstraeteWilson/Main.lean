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

public import LeanAportes.VerstraeteWilson.Upper

@[expose] public section

/-! # The theorem of Verstraete and Wilson

For `r ≥ 1`, every linear `(r+1)`-uniform hypergraph without triangles, with `n` vertices and degrees at
most `d`, has an independent set of size at least `c (log d / d)^(1/r) n`, with
`c = 1 / (16 r² (r + 3))` for all `d ≥ max (e · 16 r² (r + 3)) (4 (2 r² 2^r)^(2r))` (Verstraete and Wilson, *Independent sets in hypergraphs*, Random Structures
& Algorithms 68, 2026; arXiv:2409.19908, Theorem 1). The measure, the statistic and the constants are
rewritten edge by edge; see the other files of `LeanAportes/VerstraeteWilson/`. -/

namespace LeanAportes.VerstraeteWilson

open Finset Real USystem

theorem uniform_locallySparse_indep {V : Type*} [DecidableEq V] (r : ℕ) (hr : 1 ≤ r) :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ (H : USystem V (r + 1)) (d : ℝ), D₀ ≤ d → H.IsLinear →
      ¬ H.HasTriangle → (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ d) →
      ∃ I, H.IsIndep I ∧ c * (log d / d) ^ (1 / (r : ℝ)) * H.verts.card ≤ I.card := by
  classical
  have hr1 : 1 ≤ r := hr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (16 * (r : ℝ) ^ 2 * ((r : ℝ) + 3)) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (2 * (r : ℝ) ^ 2 * 2 ^ r) := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hηpos : 0 < η := by rw [hη]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hrR
    nlinarith
  have hη1 : η ≤ 1 / 2 := by
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hrR
    nlinarith
  refine ⟨θ, hθpos, max (exp 1 / θ) (4 / η ^ (2 * r)), ?_⟩
  intro H d hd hlin htri hdeg
  have hd1 : exp 1 / θ ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : 4 / η ^ (2 * r) ≤ d := le_trans (le_max_right _ _) hd
  have he1 : exp 1 ≤ exp 1 / θ := by
    rw [le_div_iff₀ hθpos]
    exact mul_le_of_le_one_right (exp_pos 1).le hθ1
  have hdpos : 0 < d := by linarith [exp_pos 1]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = log d := ⟨_, rfl⟩
  rw [← hL]
  have hlogθ : 0 ≤ log (1 / θ) := log_nonneg (one_le_one_div hθpos hθ1)
  have hL1 : 1 + log (1 / θ) ≤ L := by
    have h := log_le_log (by positivity) hd1
    have : log (exp 1 / θ) = 1 + log (1 / θ) := by
      rw [log_div (exp_pos 1).ne' hθpos.ne', log_exp, one_div, log_inv]; ring
    rw [this, ← hL] at h
    exact h
  have hL0 : 1 ≤ L := by linarith
  have hd1' : 1 < d := by
    by_contra h
    push Not at h
    have := log_nonpos hdpos.le h
    linarith
  -- `L / d ≤ η ^ r`
  have hsqrt : 2 / η ^ r ≤ sqrt d := by
    have h := sqrt_le_sqrt hd2
    have h4 : (4 : ℝ) / η ^ (2 * r) = (2 / η ^ r) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm r 2]; norm_num
    rw [h4, sqrt_sq (by positivity)] at h
    exact h
  have hLd : L / d ≤ η ^ r := by
    have h2 : L ≤ 2 * sqrt d := hL ▸ log_le_two_sqrt hdpos
    have hs : 0 < sqrt d := sqrt_pos.mpr hdpos
    rw [div_le_iff₀ hdpos]
    have h3 : 2 ≤ η ^ r * sqrt d := by
      rw [div_le_iff₀ (by positivity)] at hsqrt
      linarith
    calc L ≤ 2 * sqrt d := h2
      _ ≤ η ^ r * sqrt d * sqrt d := mul_le_mul_of_nonneg_right h3 hs.le
      _ = η ^ r * d := by rw [mul_assoc, mul_self_sqrt hdpos.le]
  have hLpos : 0 < L := by linarith
  have hLdpos : 0 < L / d := div_pos hLpos hdpos
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (L / d) ^ (1 / (r : ℝ)) := ⟨_, rfl⟩
  rw [← hδdef]
  have hδpos : 0 < δ := hδdef ▸ rpow_pos_of_pos hLdpos _
  have hδr : δ ^ r = L / d := by
    rw [hδdef, ← rpow_natCast, ← rpow_mul hLdpos.le, one_div, inv_mul_cancel₀ hr0.ne', rpow_one]
  have hδη : δ ≤ η := by
    have h := rpow_le_rpow hLdpos.le hLd (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rwa [← rpow_natCast η r, ← rpow_mul hηpos.le, mul_one_div_cancel hr0.ne', rpow_one,
      ← hδdef] at h
  have hδsmall : (r : ℝ) ^ 2 * 2 ^ r * δ ≤ 1 / 2 := by
    have h1 : (r : ℝ) ^ 2 * 2 ^ r * η = 1 / 2 := by rw [hη]; field_simp
    have h2 : 0 ≤ (r : ℝ) ^ 2 * 2 ^ r := by positivity
    have := mul_le_mul_of_nonneg_left hδη h2
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ, Dv = d ^ (1 / (r : ℝ)) := ⟨_, rfl⟩
  have hD : 1 < Dv := hDv ▸ one_lt_rpow hd1' (by positivity)
  have hlogD : log Dv = L / r := by rw [hDv, log_rpow hdpos, ← hL]; ring
  have hδD : δ * Dv = L ^ (1 / (r : ℝ)) := by
    rw [hδdef, hDv, ← mul_rpow hLdpos.le hdpos.le, div_mul_cancel₀ _ hdpos.ne']
  have hrδd : (r : ℝ) * δ ^ r * d = r * L := by rw [hδr]; field_simp
  -- the independent sets
  obtain ⟨Ind, hInd⟩ : ∃ Ind : Finset (Finset V), Ind = H.verts.powerset.filter H.IsIndep :=
    ⟨_, rfl⟩
  have hemp : (∅ : Finset V) ∈ Ind := hInd ▸ mem_filter.mpr ⟨empty_mem_powerset _, indep_empty⟩
  obtain ⟨I0, hI0, hmax⟩ := Ind.exists_max_image card ⟨∅, hemp⟩
  have hI0' : H.IsIndep I0 := (mem_filter.mp (hInd ▸ hI0)).2
  refine ⟨I0, hI0', ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = I0.card := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = H.verts.card := ⟨_, rfl⟩
  rw [← hm, ← hn]
  have hmI : ∀ I ∈ Ind, I.card ≤ m := fun I hI => hm ▸ hmax I hI
  by_contra hlt
  push Not at hlt
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    have : θ * δ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  -- the Gibbs sums
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ I ∈ H.verts.powerset, H.wt δ I := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    have h := single_le_sum (f := fun I => H.wt δ I) (fun I _ => wt_nonneg δ I)
      (empty_mem_powerset H.verts)
    simp only [wt_empty] at h
    rw [hW]; exact h
  have hWpos : 0 < W := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = log Dv / (16 * r) := ⟨_, rfl⟩
  have hlow : ∀ v ∈ H.verts, μ * W ≤ ∑ I ∈ H.verts.powerset, H.wt δ I * H.stat δ Dv v I := by
    intro v hv
    rw [hμ, hW]
    exact lower_v hr1 hlin htri hδpos.le hδsmall hD hv
  have hsum1 : n * (μ * W) ≤
      ∑ I ∈ H.verts.powerset, H.wt δ I * ∑ v ∈ H.verts, H.stat δ Dv v I := by
    calc (n : ℝ) * (μ * W) = ∑ _v ∈ H.verts, μ * W := by rw [sum_const, nsmul_eq_mul, hn]
      _ ≤ ∑ v ∈ H.verts, ∑ I ∈ H.verts.powerset, H.wt δ I * H.stat δ Dv v I := sum_le_sum hlow
      _ = ∑ I ∈ H.verts.powerset, ∑ v ∈ H.verts, H.wt δ I * H.stat δ Dv v I := sum_comm
      _ = _ := sum_congr rfl fun I _ => (mul_sum _ _ _).symm
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = δ * Dv + r * δ ^ r * d := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    have : 0 < Dv := by linarith
    positivity
  have hpt : ∀ I ∈ H.verts.powerset, δ * (H.wt δ I * ∑ v ∈ H.verts, H.stat δ Dv v I) ≤
      H.wt δ I * (Kc * m + H.zW δ I) := by
    intro I hI
    by_cases hind : H.IsIndep I
    · have hu := upper_pointwise hr1 hδpos.le hdeg hind (D := Dv)
      rw [← hKc] at hu
      have hcard : (I.card : ℝ) ≤ m := by
        exact_mod_cast hmI I (hInd ▸ mem_filter.mpr ⟨hI, hind⟩)
      have hw := wt_nonneg (H := H) δ I
      have hK : Kc * I.card ≤ Kc * m := mul_le_mul_of_nonneg_left hcard hKc0
      calc δ * (H.wt δ I * ∑ v ∈ H.verts, H.stat δ Dv v I)
          = H.wt δ I * (δ * ∑ v ∈ H.verts, H.stat δ Dv v I) := by ring
        _ ≤ H.wt δ I * (Kc * I.card + H.zW δ I) := mul_le_mul_of_nonneg_left hu hw
        _ ≤ H.wt δ I * (Kc * m + H.zW δ I) := mul_le_mul_of_nonneg_left (by linarith) hw
    · rw [wt_of_not_indep (mem_powerset.mp hI) hind]
      simp
  have hsum2 : δ * ∑ I ∈ H.verts.powerset, H.wt δ I * ∑ v ∈ H.verts, H.stat δ Dv v I ≤
      Kc * m * W + ∑ I ∈ H.verts.powerset, H.wt δ I * H.zW δ I := by
    rw [mul_sum]
    calc _ ≤ ∑ I ∈ H.verts.powerset, H.wt δ I * (Kc * m + H.zW δ I) := sum_le_sum hpt
      _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hW]
        ring
  have hZ : ∑ I ∈ H.verts.powerset, H.wt δ I * H.zW δ I =
      ∑ I ∈ Ind, exp (-H.zW δ I) * H.zW δ I := by
    rw [hInd, sum_filter]
    refine sum_congr rfl fun I hI => ?_
    by_cases h : H.IsIndep I
    · rw [if_pos h, wt_of_indep h]
    · rw [if_neg h, wt_of_not_indep (mem_powerset.mp hI) h, zero_mul]
  have hWI : W = ∑ I ∈ Ind, exp (-H.zW δ I) := by
    rw [hW, hInd, sum_filter]
    refine sum_congr rfl fun I hI => ?_
    by_cases h : H.IsIndep I
    · rw [if_pos h, wt_of_indep h]
    · rw [if_neg h, wt_of_not_indep (mem_powerset.mp hI) h]
  have hgibbs := gibbs Ind (H.zW δ)
  rw [← hZ, ← hWI] at hgibbs
  have hlogW : 0 ≤ log W := log_nonneg hW1
  have hθδ : 0 < θ * δ := mul_pos hθpos hδpos
  have hθδ1 : θ * δ ≤ 1 := mul_le_one₀ hθ1 hδpos.le hδ1
  have hcount := log_card_indep_le Ind
    (fun I hI => mem_powerset.mp (mem_filter.mp (hInd ▸ hI)).1) ⟨∅, hemp⟩ hmI hθδ hθδ1
  rw [← hn] at hcount
  have h1 : δ * (n * (μ * W)) ≤ Kc * m * W + W * (log Ind.card - log W) := by
    have := mul_le_mul_of_nonneg_left hsum1 hδpos.le
    linarith
  have h2 : W * (log Ind.card - log W) ≤ W * (m * log (1 / (θ * δ)) + θ * δ * n) :=
    mul_le_mul_of_nonneg_left (by linarith) hWpos.le
  have hkeyW : W * (δ * n * μ) ≤ W * (Kc * m + (m * log (1 / (θ * δ)) + θ * δ * n)) := by
    calc W * (δ * n * μ) = δ * (n * (μ * W)) := by ring
      _ ≤ Kc * m * W + W * (log Ind.card - log W) := h1
      _ ≤ Kc * m * W + W * (m * log (1 / (θ * δ)) + θ * δ * n) := by linarith
      _ = W * (Kc * m + (m * log (1 / (θ * δ)) + θ * δ * n)) := by ring
  have hkey : δ * n * μ ≤ Kc * m + (m * log (1 / (θ * δ)) + θ * δ * n) :=
    le_of_mul_le_mul_left hkeyW hWpos
  -- the bracket
  have hKcL : Kc = L ^ (1 / (r : ℝ)) + r * L := by rw [hKc, hδD, hrδd]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = L ^ (1 / (r : ℝ)) + r * L + log (1 / (θ * δ)) := ⟨_, rfl⟩
  have hlog1 : 0 ≤ log (1 / (θ * δ)) := log_nonneg (one_le_one_div hθδ hθδ1)
  have hLr : 0 < L ^ (1 / (r : ℝ)) := rpow_pos_of_pos hLpos _
  have hBpos : 0 < B := by
    have : 0 < (r : ℝ) * L := mul_pos hr0 hLpos
    rw [hB]; linarith
  have hmB : m * B < θ * δ * n * B := mul_lt_mul_of_pos_right hlt hBpos
  have hμL : μ = L / (16 * (r : ℝ) ^ 2) := by rw [hμ, hlogD]; field_simp
  have hkey' : δ * n * μ ≤ m * B + θ * δ * n := by
    have : Kc * m + (m * log (1 / (θ * δ)) + θ * δ * n) = m * B + θ * δ * n := by
      rw [hKcL, hB]; ring
    rw [this] at hkey
    exact hkey
  have hlt2 : δ * n * (L / (16 * (r : ℝ) ^ 2)) < δ * n * (θ * (B + 1)) := by
    rw [← hμL]
    have e : δ * n * (θ * (B + 1)) = θ * δ * n * B + θ * δ * n := by ring
    rw [e]
    linarith
  have hδn : 0 < δ * n := mul_pos hδpos hnpos
  have hlt3 : L / (16 * (r : ℝ) ^ 2) < θ * (B + 1) := lt_of_mul_lt_mul_left hlt2 hδn.le
  -- `B + 1 ≤ (r + 3) L`
  have hrp : L ^ (1 / (r : ℝ)) ≤ L := by
    have := rpow_le_rpow_of_exponent_le hL0 (show 1 / (r : ℝ) ≤ 1 by
      rw [div_le_one hr0]; exact hrR)
    rwa [rpow_one] at this
  have hlogδ : -log δ ≤ L := by
    have hlL : 0 ≤ log L := log_nonneg hL0
    rw [hδdef, log_rpow hLdpos, log_div hLpos.ne' hdpos.ne', ← hL]
    have h1 : -(1 / (r : ℝ) * (log L - L)) = (L - log L) / r := by ring
    rw [h1, div_le_iff₀ hr0]
    have : L ≤ L * r := le_mul_of_one_le_right hLpos.le hrR
    linarith
  have hlogθδ : log (1 / (θ * δ)) = log (1 / θ) - log δ := by
    rw [one_div, one_div, log_inv, log_inv, log_mul hθpos.ne' hδpos.ne']; ring
  have hB1 : B + 1 ≤ (r : ℝ) * L + 3 * L := by
    rw [hB, hlogθδ]
    linarith
  have hfin : θ * ((r : ℝ) * L + 3 * L) = L / (16 * (r : ℝ) ^ 2) := by
    rw [hθ]; field_simp
  have : θ * (B + 1) ≤ θ * ((r : ℝ) * L + 3 * L) := mul_le_mul_of_nonneg_left hB1 hθpos.le
  linarith

end LeanAportes.VerstraeteWilson

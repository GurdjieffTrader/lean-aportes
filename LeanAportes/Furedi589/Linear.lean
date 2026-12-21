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

public import LeanAportes.Furedi589.Sampling
public import LeanAportes.Furedi589.Counting

@[expose] public section

/-! # Duke, Lefmann and Rödl: independent sets in linear triple systems

A linear triple system with `n` vertices and degrees at most `d` has an independent set of size at
least `c √(log d / d) n` (R. A. Duke, H. Lefmann and V. Rödl, *On uncrowded hypergraphs*, Random
Structures & Algorithms 6 (1995), 209--212). The proof reduces to the case without triangles
(`LeanAportes.VerstraeteWilson.uniform_locallySparse_indep` with `r = 2`): keep each vertex with
probability `p = 1 / (3 d^{2/5})`, remove one vertex from every triangle left and every vertex of
degree more than `K = 4 d^{1/5} / 9`, and apply that theorem with degree bound `K`. -/

namespace LeanAportes.Furedi589

open Finset Real LeanAportes.VerstraeteWilson Triples

variable {V : Type*} [DecidableEq V]

theorem linear_indep :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ (H : USystem V 3) (d : ℝ), D₀ ≤ d → H.IsLinear →
      (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ d) →
      ∃ I, H.IsIndep I ∧ c * sqrt (log d / d) * H.verts.card ≤ I.card := by
  classical
  obtain ⟨c₀, hc₀, D₁, hVW⟩ := uniform_locallySparse_indep (V := V) 2 (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max 6 (9 / 4 * D₁) := ⟨_, rfl⟩
  have hM6 : 6 ≤ M := hM ▸ le_max_left _ _
  have hMD : 9 / 4 * D₁ ≤ M := hM ▸ le_max_right _ _
  refine ⟨c₀ / 20, by positivity, M ^ 5, ?_⟩
  intro H d hd hlin hdeg
  have hM5 : (6 : ℝ) ^ 5 ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) hM6 5
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  -- `q = d^{1/5}`, `p = 1 / (3 q²)`, `K = 4 q / 9`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = d ^ ((1 : ℝ) / 5) := ⟨_, rfl⟩
  have hq5 : q ^ 5 = d := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have hqM : M ≤ q := by
    have hMM : (M ^ 5) ^ ((1 : ℝ) / 5) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [← hMM, hq]
    exact Real.rpow_le_rpow (by positivity) hd (by norm_num)
  have hq6 : 6 ≤ q := hM6.trans hqM
  have hqpos : 0 < q := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / (3 * q ^ 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * q / 9 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]; nlinarith
  have hKpos : 0 < K := by rw [hK]; positivity
  have hD₁K : D₁ ≤ K := by rw [hK]; linarith
  -- the random subset
  set U := H.verts with hU
  set n : ℝ := (U.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  let F : Finset V → ℝ := fun S => (S.card : ℝ) - (((triSets H).filter (· ⊆ S)).card : ℝ)
    - 3 / K * ((H.edges.filter (· ⊆ S)).card : ℝ)
  have havg : p * n / 2 ≤ ∑ S ∈ U.powerset, wP U p S * F S := by
    have e1 := sum_wP_card U p
    have e2 := sum_wP_count U (triSets H) (fun t ht => triSets_sub H ht) p
    have e3 := sum_wP_count U H.edges (fun e he => H.edge_sub e he) p
    have hF : ∀ S, wP U p S * F S = wP U p S * (S.card : ℝ)
        - wP U p S * (((triSets H).filter (· ⊆ S)).card : ℝ)
        - 3 / K * (wP U p S * ((H.edges.filter (· ⊆ S)).card : ℝ)) := fun S => by
      simp only [F]; ring
    rw [sum_congr rfl fun S _ => hF S, sum_sub_distrib, sum_sub_distrib, ← mul_sum, e1, e2, e3]
    have hT : ∑ t ∈ triSets H, p ^ t.card ≤ 9 * n * d ^ 2 * p ^ 6 := by
      calc ∑ t ∈ triSets H, p ^ t.card ≤ ∑ _t ∈ triSets H, p ^ 6 :=
            sum_le_sum fun t ht => pow_le_pow_of_le_one hp0.le hp1 (six_le_card H hlin ht)
        _ = ((triSets H).card : ℝ) * p ^ 6 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 9 * n * d ^ 2 * p ^ 6 :=
            mul_le_mul_of_nonneg_right (card_triSets_le H hlin hdeg) (by positivity)
    have hE : ∑ e ∈ H.edges, p ^ e.card ≤ n * d / 3 * p ^ 3 := by
      calc ∑ e ∈ H.edges, p ^ e.card = ∑ _e ∈ H.edges, p ^ 3 :=
            sum_congr rfl fun e he => by rw [H.card_edge e he]
        _ = (H.edges.card : ℝ) * p ^ 3 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ n * d / 3 * p ^ 3 :=
            mul_le_mul_of_nonneg_right (card_edges_le H hdeg) (by positivity)
    have hE' : 3 / K * ∑ e ∈ H.edges, p ^ e.card ≤ 3 / K * (n * d / 3 * p ^ 3) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have hbr : p / 2 - 9 * d ^ 2 * p ^ 6 - 3 / K * (d / 3) * p ^ 3 = 23 / (324 * q ^ 2) := by
      rw [← hq5, hK, hp]; field_simp; ring
    have hid : p * n - 9 * n * d ^ 2 * p ^ 6 - 3 / K * (n * d / 3 * p ^ 3) =
        p * n / 2 + n * (p / 2 - 9 * d ^ 2 * p ^ 6 - 3 / K * (d / 3) * p ^ 3) := by ring
    rw [hbr] at hid
    have : 0 ≤ n * (23 / (324 * q ^ 2)) := by positivity
    linarith
  obtain ⟨S, hSU, hS⟩ := exists_ge_avg U hp0.le hp1 F
  -- delete one vertex of each triangle and the vertices of high degree
  obtain ⟨R, hRcard, hRhit⟩ := exists_hitting ((triSets H).filter (· ⊆ S)) fun t ht =>
    card_pos.mp (by have := six_le_card H hlin (mem_filter.mp ht).1; omega)
  set High := S.filter fun v => K < ((restrict H S).degree v : ℝ) with hHigh
  set S' := S \ (R ∪ High) with hS'
  have hS'S : S' ⊆ S := sdiff_subset
  have hcard : p * n / 2 ≤ (S'.card : ℝ) := by
    have h1 : S.card ≤ S'.card + (R ∪ High).card := card_le_card_sdiff_add_card
    have h2 : (R ∪ High).card ≤ R.card + High.card := card_union_le _ _
    have h3 := card_high_le H S hKpos
    have h1' : (S.card : ℝ) ≤ S'.card + R.card + High.card := by exact_mod_cast h1.trans (by omega)
    have hR' : (R.card : ℝ) ≤ (((triSets H).filter (· ⊆ S)).card : ℝ) := by exact_mod_cast hRcard
    have hF' : F S = (S.card : ℝ) - (((triSets H).filter (· ⊆ S)).card : ℝ)
        - 3 / K * ((H.edges.filter (· ⊆ S)).card : ℝ) := rfl
    have h3' : (High.card : ℝ) ≤ 3 / K * ((H.edges.filter (· ⊆ S)).card : ℝ) := by
      rw [div_mul_eq_mul_div]; exact h3
    linarith
  -- the system on `S'` has no triangle and degrees at most `K`
  have hlin' := restrict_linear H hlin S'
  have htri' : ¬ (restrict H S').HasTriangle := by
    intro htri
    obtain ⟨t, ht, htS'⟩ := triSets_of_restrict H htri
    obtain ⟨x, hxt, hxR⟩ := hRhit t (mem_filter.mpr ⟨ht, htS'.trans hS'S⟩)
    have hx := htS' hxt
    rw [hS', mem_sdiff] at hx
    exact hx.2 (mem_union_left _ hxR)
  have hdeg' : ∀ v ∈ (restrict H S').verts, ((restrict H S').degree v : ℝ) ≤ K := by
    intro v hv
    have hv' : v ∈ S' := hv
    rw [hS', mem_sdiff] at hv'
    have hnot : ¬ K < ((restrict H S).degree v : ℝ) := fun h =>
      hv'.2 (mem_union_right _ (mem_filter.mpr ⟨hv'.1, h⟩))
    exact (Nat.cast_le.mpr (restrict_degree_mono H hS'S v)).trans (not_lt.mp hnot)
  obtain ⟨I, hI, hIcard⟩ := hVW (restrict H S') K hD₁K hlin' htri' hdeg'
  refine ⟨I, indep_of_restrict H (hS'S.trans hSU) hI, ?_⟩
  have hroot : (log K / K) ^ (1 / ((2 : ℕ) : ℝ)) = sqrt (log K / K) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hroot] at hIcard
  change c₀ * sqrt (log K / K) * (S'.card : ℝ) ≤ I.card at hIcard
  -- compare `√(log K / K) p` with `√(log d / d)`
  have hlogq : log d = 5 * log q := by rw [← hq5, Real.log_pow]; norm_num
  have hK2 : q ≤ K ^ 2 := by rw [hK]; nlinarith
  have hlogK : log q ≤ 2 * log K := by
    have := Real.log_le_log hqpos hK2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogq0 : 0 ≤ log q := Real.log_nonneg (by linarith)
  have hxp : log K / K * p ^ 2 = log K / (4 * d) := by
    rw [← hq5, hK, hp]; field_simp; ring
  have hy : log d / d / 100 ≤ log K / K * p ^ 2 := by
    rw [hxp, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlogK hd0.le, mul_nonneg hd0.le hlogq0]
  have hkey : sqrt (log d / d) / 10 ≤ sqrt (log K / K) * p := by
    have h100 : sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have := Real.sqrt_le_sqrt hy
    rwa [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 100), h100,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hp0.le] at this
  have hs0 : 0 ≤ c₀ * sqrt (log K / K) := by positivity
  calc c₀ / 20 * sqrt (log d / d) * (H.verts.card : ℝ) = c₀ / 2 * n * (sqrt (log d / d) / 10) := by
        rw [hn]; ring
    _ ≤ c₀ / 2 * n * (sqrt (log K / K) * p) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = c₀ * sqrt (log K / K) * (p * n / 2) := by ring
    _ ≤ c₀ * sqrt (log K / K) * (S'.card : ℝ) := mul_le_mul_of_nonneg_left hcard hs0
    _ ≤ I.card := hIcard

end LeanAportes.Furedi589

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

public import LeanAportes.VerstraeteWilson.Local

@[expose] public section

/-! # The upper bound (Claims 1 and 2 of Verstraete and Wilson)

On an independent set the weight is `exp (-zW δ I)`; the statistic summed over the vertices is at most
`(δ D + r δ^r d) |I| + zW δ I` after multiplying by `δ` (Claim 1, edge by edge), and the Gibbs mean of
`zW` is at most `log` of the number of independent sets (entropy). -/

namespace LeanAportes.VerstraeteWilson

open Finset Real

/-- Entropy bound for a finite Gibbs measure with weights `exp (-z i)`. -/
theorem gibbs {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    ∑ i ∈ s, exp (-z i) * z i ≤
      (∑ i ∈ s, exp (-z i)) * (log s.card - log (∑ i ∈ s, exp (-z i))) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  set W := ∑ i ∈ s, exp (-z i) with hWdef
  have hW : 0 < W := sum_pos (fun i _ => exp_pos _) hs
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have key : ∀ i ∈ s, exp (-z i) * z i - exp (-z i) * (log s.card - log W) ≤
      W / s.card - exp (-z i) := by
    intro i _
    have hw := exp_pos (-z i)
    have hx : 0 < W / (s.card * exp (-z i)) := by positivity
    have hl := log_le_sub_one_of_pos hx
    rw [log_div hW.ne' (by positivity), log_mul hN.ne' hw.ne', log_exp] at hl
    have h2 : exp (-z i) * (W / (s.card * exp (-z i)) - 1) = W / s.card - exp (-z i) := by
      field_simp
    calc exp (-z i) * z i - exp (-z i) * (log s.card - log W)
        = exp (-z i) * (log W - (log s.card + -z i) ) := by ring
      _ ≤ exp (-z i) * (W / (s.card * exp (-z i)) - 1) := mul_le_mul_of_nonneg_left hl hw.le
      _ = W / s.card - exp (-z i) := h2
  have hsum := sum_le_sum key
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at hsum
  have : (s.card : ℝ) * (W / s.card) = W := by field_simp
  linarith

/-- `∑_{j ≤ m} C(n, j) x^m ≤ exp (x n)` for `0 ≤ x ≤ 1`. -/
theorem sum_choose_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n m : ℕ) :
    (∑ j ∈ range (m + 1), (n.choose j : ℝ)) * x ^ m ≤ exp (x * n) := by
  rw [sum_mul]
  calc ∑ j ∈ range (m + 1), (n.choose j : ℝ) * x ^ m
      ≤ ∑ j ∈ range (m + 1), (n.choose j : ℝ) * x ^ j := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 hj') (by positivity)
    _ = ∑ j ∈ range (m + 1) ∩ range (n + 1), (n.choose j : ℝ) * x ^ j := by
        refine (sum_subset inter_subset_left fun j hj hj' => ?_).symm
        have : n < j := by
          by_contra h
          exact hj' (mem_inter.mpr ⟨hj, mem_range.mpr (by omega)⟩)
        simp [Nat.choose_eq_zero_of_lt this]
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * x ^ j :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ => by positivity
    _ = (x + 1) ^ n := by
        rw [add_pow]
        refine sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, mul_comm]
    _ ≤ exp x ^ n := pow_le_pow_left₀ (by linarith) (add_one_le_exp x) n
    _ = exp (x * n) := by rw [← exp_nat_mul, mul_comm]

namespace USystem

variable {V : Type*} [DecidableEq V] {r : ℕ} (H : USystem V (r + 1))

/-- The exponent of the weight. -/
noncomputable def zW (δ : ℝ) (I : Finset V) : ℝ := ∑ e ∈ H.edges, gW r δ (e ∩ I).card

variable {H}

theorem card_inter_le_of_indep {I : Finset V} (hI : H.IsIndep I) {e : Finset V}
    (he : e ∈ H.edges) : (e ∩ I).card ≤ r := by
  have hcard := H.card_edge e he
  have hss : e ∩ I ⊂ e := by
    refine (ssubset_iff_of_subset inter_subset_left).mpr ?_
    by_contra h
    push Not at h
    exact hI.2 e he fun x hx => (mem_inter.mp (h x hx)).2
  have := card_lt_card hss
  omega

theorem wt_of_indep {δ : ℝ} {I : Finset V} (hI : H.IsIndep I) :
    H.wt δ I = exp (-H.zW δ I) := by
  unfold wt zW
  rw [← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun e he => ?_
  simp [phi, card_inter_le_of_indep hI he]

theorem wt_of_not_indep {δ : ℝ} {I : Finset V} (hsub : I ⊆ H.verts) (hI : ¬ H.IsIndep I) :
    H.wt δ I = 0 := by
  unfold IsIndep at hI
  push Not at hI
  obtain ⟨e, he, heI⟩ := hI hsub
  unfold wt
  refine prod_eq_zero he (phi_of_lt ?_)
  rw [inter_eq_left.mpr heI, H.card_edge e he]
  omega

theorem wt_nonneg (δ : ℝ) (I : Finset V) : 0 ≤ H.wt δ I :=
  prod_nonneg fun _ _ => phi_nonneg _

theorem wt_empty (δ : ℝ) : H.wt δ ∅ = 1 := by
  unfold wt
  exact prod_eq_one fun e _ => by simp [phi_zero]

theorem indep_empty : H.IsIndep ∅ := by
  refine ⟨empty_subset _, fun e he h => ?_⟩
  have := H.card_edge e he
  rw [subset_empty.mp h, card_empty] at this
  omega

theorem sum_card_inter (I : Finset V) :
    ∑ e ∈ H.edges, (e ∩ I).card = ∑ u ∈ I, H.degree u := by
  simp only [card_eq_sum_ones, degree]
  exact sum_comm' fun e u => by
    simp only [mem_inter, mem_filter]
    tauto

theorem stat_of_mem (δ D : ℝ) {v : V} {I : Finset V} (h : v ∈ I) : H.stat δ D v I = D := by
  unfold stat; rw [if_pos h]

theorem stat_of_not_mem (δ D : ℝ) {v : V} {I : Finset V} (h : v ∉ I) :
    H.stat δ D v I = ∑ e ∈ H.edges.filter (v ∈ ·), psi r δ (e ∩ I).card := by
  unfold stat; rw [if_neg h]

/-- Claim 1, multiplied by `δ`. -/
theorem upper_pointwise (hr : 1 ≤ r) {δ D d : ℝ} (hδ : 0 ≤ δ)
    (hdeg : ∀ u ∈ H.verts, (H.degree u : ℝ) ≤ d) {I : Finset V} (hI : H.IsIndep I) :
    δ * ∑ v ∈ H.verts, H.stat δ D v I ≤ (δ * D + r * δ ^ r * d) * I.card + H.zW δ I := by
  have hIv := hI.1
  rw [← sum_filter_add_sum_filter_not H.verts (· ∈ I)]
  have hin : ∑ v ∈ H.verts.filter (· ∈ I), H.stat δ D v I = D * I.card := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hIv]
    rw [sum_congr rfl fun v hv => stat_of_mem δ D hv, sum_const, nsmul_eq_mul, mul_comm]
  have hout : ∑ v ∈ H.verts.filter (fun v => ¬ v ∈ I), H.stat δ D v I =
      ∑ e ∈ H.edges, ((e.filter (fun v => ¬ v ∈ I)).card : ℝ) * psi r δ (e ∩ I).card := by
    have h1 : ∑ v ∈ H.verts.filter (fun v => ¬ v ∈ I), H.stat δ D v I =
        ∑ v ∈ H.verts.filter (fun v => ¬ v ∈ I),
          ∑ e ∈ H.edges.filter (v ∈ ·), psi r δ (e ∩ I).card :=
      sum_congr rfl fun v hv => stat_of_not_mem δ D (mem_filter.mp hv).2
    rw [h1]
    rw [sum_comm' (t' := H.edges) (s' := fun e => e.filter (fun v => ¬ v ∈ I))]
    · exact sum_congr rfl fun e _ => by rw [sum_const, nsmul_eq_mul]
    · intro v e
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨_, hvI⟩, he, hve⟩
        exact ⟨⟨hve, hvI⟩, he⟩
      · rintro ⟨⟨hve, hvI⟩, he⟩
        exact ⟨⟨H.edge_sub e he hve, hvI⟩, he, hve⟩
  rw [hin, hout, mul_add, mul_sum]
  have hcardout : ∀ e ∈ H.edges,
      ((e.filter (fun v => ¬ v ∈ I)).card : ℝ) = (r : ℝ) + 1 - (e ∩ I).card := by
    intro e he
    have h := card_filter_add_card_filter_not (s := e) (fun v => v ∈ I)
    rw [filter_mem_eq_inter, H.card_edge e he] at h
    have : ((e ∩ I).card : ℝ) + (e.filter (fun v => ¬ v ∈ I)).card = (r : ℝ) + 1 := by
      exact_mod_cast h
    linarith
  have hedge : ∀ e ∈ H.edges,
      δ * (((e.filter (fun v => ¬ v ∈ I)).card : ℝ) * psi r δ (e ∩ I).card) ≤
        r * δ ^ r * (e ∩ I).card + gW r δ (e ∩ I).card := by
    intro e he
    rw [hcardout e he]
    refine delta_mul_psi_le hr hδ ?_
    rw [← H.card_edge e he]
    exact card_le_card inter_subset_left
  have hsum : ∑ e ∈ H.edges, δ * (((e.filter (fun v => ¬ v ∈ I)).card : ℝ) * psi r δ (e ∩ I).card) ≤
      (r : ℝ) * δ ^ r * ∑ e ∈ H.edges, ((e ∩ I).card : ℝ) + ∑ e ∈ H.edges, gW r δ (e ∩ I).card := by
    calc _ ≤ ∑ e ∈ H.edges, ((r : ℝ) * δ ^ r * (e ∩ I).card + gW r δ (e ∩ I).card) :=
          sum_le_sum hedge
      _ = _ := by rw [sum_add_distrib, mul_sum]
  have hdegsum : (∑ e ∈ H.edges, ((e ∩ I).card : ℝ)) ≤ d * I.card := by
    have h := H.sum_card_inter I
    have h' : (∑ e ∈ H.edges, ((e ∩ I).card : ℝ)) = ∑ u ∈ I, (H.degree u : ℝ) := by
      exact_mod_cast h
    rw [h']
    calc ∑ u ∈ I, (H.degree u : ℝ) ≤ ∑ _u ∈ I, d := sum_le_sum fun u hu => hdeg u (hIv hu)
      _ = d * I.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hrδ : 0 ≤ (r : ℝ) * δ ^ r := by positivity
  have h3 : (r : ℝ) * δ ^ r * ∑ e ∈ H.edges, ((e ∩ I).card : ℝ) ≤ (r : ℝ) * δ ^ r * (d * I.card) :=
    mul_le_mul_of_nonneg_left hdegsum hrδ
  unfold zW
  linarith

/-- Counting the independent sets: `log #indep ≤ m log (1/x) + x n`. -/
theorem log_card_indep_le (Ind : Finset (Finset V)) (hInd : ∀ I ∈ Ind, I ⊆ H.verts)
    (hne : Ind.Nonempty) {m : ℕ} (hm : ∀ I ∈ Ind, I.card ≤ m) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) :
    log Ind.card ≤ m * log (1 / x) + x * H.verts.card := by
  have hsub : Ind ⊆ (range (m + 1)).biUnion (fun j => powersetCard j H.verts) := by
    intro I hI
    rw [mem_biUnion]
    exact ⟨I.card, mem_range.mpr (Nat.lt_succ_of_le (hm I hI)),
      mem_powersetCard.mpr ⟨hInd I hI, rfl⟩⟩
  have hcard : (Ind.card : ℝ) ≤ ∑ j ∈ range (m + 1), (H.verts.card.choose j : ℝ) := by
    have h1 := (card_le_card hsub).trans card_biUnion_le
    simp only [card_powersetCard] at h1
    exact_mod_cast h1
  have hpos : (0 : ℝ) < Ind.card := by exact_mod_cast hne.card_pos
  have h2 := sum_choose_mul_pow_le hx0.le hx1 H.verts.card m
  have h3 : (Ind.card : ℝ) * x ^ m ≤ exp (x * H.verts.card) :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans h2
  have h4 := log_le_log (by positivity) h3
  rw [log_mul hpos.ne' (by positivity), log_pow, log_exp] at h4
  rw [one_div, log_inv]
  linarith

end USystem

end LeanAportes.VerstraeteWilson

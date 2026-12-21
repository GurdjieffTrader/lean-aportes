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

public import LeanAportes.Erdos1208.Sidon.Prune
public import LeanAportes.Erdos1208.Sidon.Rich

@[expose] public section

/-! # Assembly: a distinct-distance subset of size `≫ n^{1/3}`, from the incidence bounds

With `λ = n^{1/3000}`, prune `P` with `κ = ⌈λ^1800⌉`, take the system of distance coincidences with
threshold `t = λ^3980`, sample with `p = λ^-1999` and apply `rank4_sample_indep` with
`d = 192000 K λ³ log λ`. The inputs are the bounds (b0), (c1) and (c3), and the rich sum: the
incidences of at most `λ^3000` points with the circles centred at them with at most `2 λ^900` radii
are `O(λ^4872)`. They are hypotheses here. -/

namespace LeanAportes.Erdos1208.Sidon

open Finset Real

theorem rpow_lam {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (r : ℝ) (hr : r = k / 3000) :
    x ^ r = (x ^ (1 / 3000 : ℝ)) ^ k := by
  rw [← rpow_natCast, ← rpow_mul hx, hr]; congr 1; ring

/-- Ordered pairs at the distances of `E` inject into the incidences of `Q` with `Q × E`. -/
theorem card_dist_mem_le_incidences (Q : Finset Point) (E : Finset ℝ) :
    (Q.offDiag.filter fun x => dist x.1 x.2 ∈ E).card ≤ incidences Q (Q ×ˢ E) := by
  unfold incidences
  refine card_le_card_of_injOn (fun x => (x.1, (x.2, dist x.1 x.2))) (fun x hx => ?_) ?_
  · obtain ⟨hx, hE⟩ := mem_filter.mp hx
    obtain ⟨h1, h2, -⟩ := mem_offDiag.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, mem_product.mpr ⟨h2, hE⟩⟩, rfl⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

/-- Ordered pairs at a distance repeated more than `t` times, from the rich sum: once
`K l^4872 < t l^900`, the rich distances are fewer than `l^900`, so the rich sum applies to all of
them. -/
theorem card_richPairs_le_of_rich {K l t : ℝ} (hl : 1 ≤ l) (ht0 : 0 ≤ t)
    (hRich : ∀ (Q : Finset Point) (D : Finset ℝ), (Q.card : ℝ) ≤ l ^ 3000 → (∀ d ∈ D, 0 < d) →
      (D.card : ℝ) ≤ 2 * l ^ 900 → (incidences Q (Q ×ˢ D) : ℝ) ≤ K * l ^ 4872)
    {Q : Finset Point} (hQ : (Q.card : ℝ) ≤ l ^ 3000) (ht : K * l ^ 4872 < t * l ^ 900) :
    ((richPairs Q t).card : ℝ) ≤ K * l ^ 4872 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset ℝ,
      D = (Q.offDiag.image fun x => dist x.1 x.2).filter fun d => t < rep Q d := ⟨_, rfl⟩
  have hmemD : ∀ d, d ∈ D ↔ d ∈ Q.offDiag.image (fun x => dist x.1 x.2) ∧ t < rep Q d := by
    intro d
    rw [hD, mem_filter]
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ((hmemD _).mp hd).1
    exact dist_pos.mpr (mem_offDiag.mp hx).2.2
  have hDcard : (D.card : ℝ) ≤ 2 * l ^ 900 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈l ^ 900⌉₊ := ⟨_, rfl⟩
    have hm1 : l ^ 900 ≤ (m : ℝ) := hm ▸ Nat.le_ceil _
    have hm2 : (m : ℝ) ≤ 2 * l ^ 900 := hm ▸ ceil_le_two_mul (one_le_pow₀ hl)
    have hmD : m ≤ D.card := by
      have : (m : ℝ) ≤ D.card := by linarith
      exact_mod_cast this
    obtain ⟨D', hD'D, hD'c⟩ := exists_subset_card_eq hmD
    have hup := hRich Q D' hQ (fun d hd => hDpos d (hD'D hd)) (by rw [hD'c]; exact hm2)
    obtain ⟨S, hS⟩ : ∃ S : Finset (Point × Point),
        S = Q.offDiag.filter fun x => dist x.1 x.2 ∈ D' := ⟨_, rfl⟩
    have hfib := card_eq_sum_card_fiberwise (f := fun x : Point × Point => dist x.1 x.2) (s := S)
      (t := D') (fun x hx => by rw [hS] at hx; exact (mem_filter.mp hx).2)
    have hge : ∀ d ∈ D', t ≤ ((S.filter fun x => dist x.1 x.2 = d).card : ℝ) := by
      intro d hd
      have e : (S.filter fun x => dist x.1 x.2 = d) = Q.offDiag.filter fun x => dist x.1 x.2 = d := by
        ext x
        rw [hS, mem_filter, mem_filter, mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2 ▸ hd⟩, h2⟩
      rw [e]
      exact ((hmemD d).mp (hD'D hd)).2.le
    have hlow : t * (m : ℝ) ≤ (S.card : ℝ) := by
      rw [hfib, ← hD'c]
      push_cast
      calc t * (D'.card : ℝ) = ∑ _d ∈ D', t := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum hge
    have hinc : (S.card : ℝ) ≤ incidences Q (Q ×ˢ D') := by
      rw [hS]
      exact_mod_cast card_dist_mem_le_incidences Q D'
    have := mul_le_mul_of_nonneg_left hm1 ht0
    linarith
  have hsub : richPairs Q t ⊆ Q.offDiag.filter fun x => dist x.1 x.2 ∈ D := by
    intro x hx
    obtain ⟨hx, hlt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, (hmemD _).mpr ⟨mem_image_of_mem _ hx, hlt⟩⟩
  calc ((richPairs Q t).card : ℝ) ≤ incidences Q (Q ×ˢ D) := by
        exact_mod_cast (card_le_card hsub).trans (card_dist_mem_le_incidences Q D)
    _ ≤ K * l ^ 4872 := hRich Q D hQ hDpos hDcard

/-- Centers of rich circles, from (b0). -/
theorem card_richCenters_le {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ (P : Finset Point) (C : Finset (Point × ℝ)), (∀ c ∈ C, 0 < c.2) →
      (incidences P C : ℝ) ≤
        K * ((P.card : ℝ) ^ (3 / 5 : ℝ) * (C.card : ℝ) ^ (4 / 5 : ℝ) + P.card + C.card))
    (P : Finset Point) {κ : ℕ} (hκ : 2 * K ≤ κ) :
    ((richCenters P κ).card : ℝ) ≤ (4 * K) ^ 5 * (P.card : ℝ) ^ 3 / κ ^ 5 + 4 * K * P.card / κ := by
  set S := (Incidence.circlesOf P).filter fun c => κ < (Incidence.onCircle P c).card
  have h1 : ((richCenters P κ).card : ℝ) ≤ S.card := by exact_mod_cast card_image_le
  have hS := hb P S (fun c hc => (Incidence.mem_circlesOf (mem_filter.mp hc).1).2)
  have hrich : (κ : ℝ) * S.card ≤ incidences P S := by
    rw [Incidence.incidences_eq_sum]
    push_cast
    calc (κ : ℝ) * S.card = ∑ _c ∈ S, (κ : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ S, ((Incidence.onCircle P c).card : ℝ) :=
          sum_le_sum fun c hc => by exact_mod_cast (mem_filter.mp hc).2.le
  exact h1.trans (Incidence.card_rich_le hK P S hS hκ hrich)

/-- One term of the expected count. -/
theorem term_le {p l X C : ℝ} (j a : ℕ) (hp : p * l ^ 1999 = 1) (hp0 : 0 ≤ p)
    (hX : X ≤ C * l ^ (1999 * j + a)) (hC : 80 * C * l ^ a ≤ l ^ 3000) :
    p ^ (j + 1) * X ≤ p * (l ^ 3000 / 80) := by
  have e : p ^ (j + 1) * (C * l ^ (1999 * j + a)) = p * (C * l ^ a) * (p * l ^ 1999) ^ j := by
    rw [pow_succ, pow_add l, pow_mul, mul_pow]; ring
  calc p ^ (j + 1) * X ≤ p ^ (j + 1) * (C * l ^ (1999 * j + a)) :=
        mul_le_mul_of_nonneg_left hX (pow_nonneg hp0 _)
    _ = p * (C * l ^ a) := by rw [e, hp, one_pow, mul_one]
    _ ≤ p * (l ^ 3000 / 80) := mul_le_mul_of_nonneg_left (by linarith) hp0

theorem one_lt_log_three : 1 < log 3 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have := exp_one_lt_d9
  linarith

/-- `80 C l^a ≤ l^3000` from `80 C ≤ l`. -/
theorem pow_cond {l C : ℝ} (a b : ℕ) (hb : b ≠ 0) (hab : a + b = 3000) (hl1 : 1 ≤ l)
    (hC : 80 * C ≤ l) : 80 * C * l ^ a ≤ l ^ 3000 := by
  have h1 : l ≤ l ^ b := le_self_pow₀ hl1 hb
  have h2 : 0 ≤ l ^ a := pow_nonneg (by linarith) a
  calc 80 * C * l ^ a ≤ l ^ b * l ^ a := mul_le_mul_of_nonneg_right (hC.trans h1) h2
    _ = l ^ 3000 := by rw [← pow_add, add_comm, hab]

set_option maxHeartbeats 1000000 in
/-- **Core.** -/
theorem exists_sidon_of {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ (P : Finset Point) (C : Finset (Point × ℝ)), (∀ c ∈ C, 0 < c.2) →
      (incidences P C : ℝ) ≤
        K * ((P.card : ℝ) ^ (3 / 5 : ℝ) * (C.card : ℝ) ^ (4 / 5 : ℝ) + P.card + C.card))
    (hT : ∀ P : Finset Point, ((isos P).card : ℝ) ≤ K * (P.card : ℝ) ^ (9 / 4 : ℝ))
    (hE : ∀ P : Finset Point, 2 ≤ P.card →
      ((energySet P).card : ℝ) ≤ K * (P.card : ℝ) ^ 3 * log P.card)
    (hRich : ∀ (l : ℝ) (Q : Finset Point) (D : Finset ℝ), 1 ≤ l → (Q.card : ℝ) ≤ l ^ 3000 →
      (∀ d ∈ D, 0 < d) → (D.card : ℝ) ≤ 2 * l ^ 900 → (incidences Q (Q ×ˢ D) : ℝ) ≤ K * l ^ 4872) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ P : Finset Point, N₀ ≤ P.card →
      ∃ I ⊆ P, Erdos1208.HasDistinctDistances I ∧ c * (P.card : ℝ) ^ (1 / 3 : ℝ) ≤ I.card := by
  obtain ⟨c₀, hc₀, D₀, hVW⟩ := rank4_sample_indep (V := Point)
  have hK0 : 0 ≤ K := by linarith
  have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK
  have hK2 : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
  have hK3 : K ^ 3 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
  have hK1 : K ≤ K ^ 5 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 5 by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 10 ^ 13 * K ^ 5 := ⟨_, rfl⟩
  have hM1 : 10 ^ 13 ≤ M := by rw [hM]; linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = M + max D₀ 0 + 3 := ⟨_, rfl⟩
  have hm0 := le_max_right D₀ 0
  have hm1 := le_max_left D₀ 0
  have hLK : M ≤ L := by rw [hL]; linarith
  have hL3 : 3 ≤ L := by rw [hL]; linarith
  have hLD : D₀ ≤ L := by rw [hL]; linarith
  have hs0 : 0 < (64000 * K) ^ (1 / (3 : ℝ)) := rpow_pos_of_pos (by linarith) _
  refine ⟨c₀ / 4 / (64000 * K) ^ (1 / (3 : ℝ)), div_pos (by linarith) hs0, ⌈L ^ 3000⌉₊,
    fun P hP => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = P.card := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  have hnL : L ^ 3000 ≤ n := by rw [hn]; exact (Nat.le_ceil _).trans (by exact_mod_cast hP)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = n ^ (1 / 3000 : ℝ) := ⟨_, rfl⟩
  have hl0' : 0 ≤ l := by rw [hl]; exact rpow_nonneg hn0 _
  have hnl : n = l ^ 3000 := by rw [hl, ← rpow_natCast, ← rpow_mul hn0]; norm_num
  have hlL : L ≤ l := by
    by_contra h
    push Not at h
    have : l ^ 3000 < L ^ 3000 := pow_lt_pow_left₀ h hl0' (by norm_num)
    linarith
  have hl3 : 3 ≤ l := hL3.trans hlL
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hlM : M ≤ l := hLK.trans hlL
  have hpow : ∀ a b : ℕ, a ≤ b → l ^ a ≤ l ^ b := fun a b h => pow_le_pow_right₀ hl1 h
  have hpos : ∀ a : ℕ, 0 ≤ l ^ a := fun a => pow_nonneg hl0' a
  have hself : ∀ a : ℕ, a ≠ 0 → l ≤ l ^ a := fun a ha => le_self_pow₀ hl1 ha
  have hlog1 : 1 ≤ log l := (one_lt_log_three.trans_le (log_le_log (by norm_num) hl3)).le
  have hlogl : log l ≤ l := (log_le_sub_one_of_pos hl0).trans (by linarith)
  have hlogn : log n = 3000 * log l := by rw [hnl, log_pow]; push_cast; ring
  -- κ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈l ^ 1800⌉₊ := ⟨_, rfl⟩
  have hκ1 : l ^ 1800 ≤ κ := hκ ▸ Nat.le_ceil _
  have hκ2 : (κ : ℝ) ≤ 2 * l ^ 1800 := by
    have := Nat.ceil_lt_add_one (hpos 1800)
    rw [← hκ] at this
    have : 1 ≤ l ^ 1800 := one_le_pow₀ hl1
    linarith
  have hκK : 2 * K ≤ κ := by
    have := hself 1800 (by norm_num)
    rw [hM] at hlM
    linarith
  -- the pruned set
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset Point, Q = pruned P κ := ⟨_, rfl⟩
  have hQP : Q ⊆ P := hQ ▸ pruned_subset P κ
  have hRC := card_richCenters_le hK hb P hκK
  rw [← hn] at hRC
  have hRC2 : ((richCenters P κ).card : ℝ) ≤ l ^ 3000 / 4 := by
    have hκ5 : l ^ 9000 ≤ (κ : ℝ) ^ 5 := by
      calc l ^ 9000 = (l ^ 1800) ^ 5 := by rw [← pow_mul]
        _ ≤ (κ : ℝ) ^ 5 := pow_le_pow_left₀ (hpos 1800) hκ1 5
    have hκpos : (0 : ℝ) < κ := by have := one_le_pow₀ (n := 1800) hl1; linarith
    have h4K : 0 ≤ (4 * K) ^ 5 := pow_nonneg (by linarith) 5
    have h1 : (4 * K) ^ 5 * n ^ 3 / (κ : ℝ) ^ 5 ≤ (4 * K) ^ 5 := by
      rw [div_le_iff₀ (pow_pos hκpos 5), hnl, ← pow_mul]
      exact mul_le_mul_of_nonneg_left hκ5 h4K
    have h2 : 4 * K * n / κ ≤ 4 * K * l ^ 1200 := by
      rw [div_le_iff₀ hκpos, hnl]
      have := mul_le_mul_of_nonneg_left hκ1 (mul_nonneg (by linarith : (0:ℝ) ≤ 4 * K) (hpos 1200))
      have e : l ^ 3000 = l ^ 1200 * l ^ 1800 := by rw [← pow_add]
      rw [e]
      linarith
    have h3 : (4 * K) ^ 5 ≤ l ^ 3000 / 8 := by
      have := hself 3000 (by norm_num)
      have e : (4 * K) ^ 5 = 1024 * K ^ 5 := by ring
      rw [hM] at hlM
      linarith
    have h4 : 4 * K * l ^ 1200 ≤ l ^ 3000 / 8 := by
      have h5 : 32 * K ≤ l ^ 1800 := by
        have := hself 1800 (by norm_num); rw [hM] at hlM; linarith
      have := mul_le_mul_of_nonneg_left h5 (hpos 1200)
      have e : l ^ 3000 = l ^ 1200 * l ^ 1800 := by rw [← pow_add]
      rw [e]
      linarith
    linarith
  have hN : l ^ 3000 / 4 ≤ Q.card := by
    have := card_pruned P κ
    rw [← hQ, ← hn, hnl] at this
    linarith
  have hNn : (Q.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_card hQP
  have hN2 : 2 ≤ Q.card := by
    have : (2 : ℝ) ≤ Q.card := by have := hself 3000 (by norm_num); linarith
    exact_mod_cast this
  have hP2 : 2 ≤ P.card := le_trans hN2 (card_le_card hQP)
  have hN1 : (1 : ℝ) ≤ Q.card := by
    have : (2 : ℝ) ≤ Q.card := by exact_mod_cast hN2
    linarith
  -- parameters
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = l ^ 3980 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := ht ▸ one_le_pow₀ hl1
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / l ^ 1999 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact div_pos one_pos (pow_pos hl0 _)
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (pow_pos hl0 _)]; exact one_le_pow₀ hl1
  have hpl : p * l ^ 1999 = 1 := by rw [hp]; field_simp
  -- global counts
  have hTP : ((isos P).card : ℝ) ≤ K * l ^ 6750 := by
    have := hT P
    rwa [← hn, rpow_lam hn0 6750 _ (by norm_num), ← hl] at this
  have hEP : ((energySet P).card : ℝ) ≤ 3000 * K * l ^ 9000 * log l := by
    have := hE P hP2
    have e : (l ^ 3000) ^ 3 = l ^ 9000 := by rw [← pow_mul]
    rw [← hn, hlogn, hnl, e] at this
    linarith
  have hEP' : ((energySet P).card : ℝ) ≤ 3000 * K * l ^ 9001 := by
    have h1 : l ^ 9000 * log l ≤ l ^ 9001 := by
      rw [pow_succ l 9000]; exact mul_le_mul_of_nonneg_left hlogl (hpos _)
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3000 * K by linarith)
    linarith
  have hEQ : ((energySet Q).card : ℝ) ≤ ((energySet P).card : ℝ) := by
    exact_mod_cast card_le_card (energySet_mono hQP)
  have hEQ' := hEQ.trans hEP'
  -- the pair degree bound
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (isos P).card / n := ⟨_, rfl⟩
  have hnpos : 0 < n := by rw [hnl]; exact pow_pos hl0 _
  have hAb : A ≤ 4 * K * l ^ 3750 := by
    rw [hA, div_le_iff₀ hnpos, hnl]
    have e : 4 * K * l ^ 3750 * l ^ 3000 = 4 * (K * l ^ 6750) := by
      rw [show 6750 = 3750 + 3000 by rfl, pow_add]; ring
    rw [e]
    linarith
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = t + A + n := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hn0
  have hW0 : 0 ≤ W := by rw [hWd]; linarith
  have hWb : W ≤ 6 * K * l ^ 3980 := by
    have h1 : K * l ^ 3750 ≤ K * l ^ 3980 := mul_le_mul_of_nonneg_left (hpow _ _ (by norm_num)) hK0
    have h2 : l ^ 3000 ≤ l ^ 3980 := hpow _ _ (by norm_num)
    have h3 : l ^ 3980 ≤ K * l ^ 3980 := le_mul_of_one_le_left (hpos _) hK
    rw [hWd, ht, hnl]
    linarith
  have hW : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (pairDeg Q t x y : ℝ) ≤ W := by
    intro x hx y hy hxy
    have h := pairDeg_le (t := t) (by linarith) hx hy hxy
    have hix : (isoAt Q x : ℝ) ≤ A := by
      rw [hA, hn]; subst hQ; exact pruned_iso hx
    have hiy : (isoAt Q y : ℝ) ≤ A := by
      rw [hA, hn]; subst hQ; exact pruned_iso hy
    rw [hWd]
    linarith
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = 4 * (energySet P).card / n := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBd]; exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hn0
  have hB : ∀ x ∈ Q, (deg Q t x : ℝ) ≤ B := by
    intro x hx
    have h1 : (deg Q t x : ℝ) ≤ energyAt Q x := by exact_mod_cast deg_le_energyAt Q t x
    refine h1.trans ?_
    rw [hBd, hn]; subst hQ; exact pruned_energy hx
  have hBb : B ≤ 12000 * K * l ^ 6001 := by
    rw [hBd, div_le_iff₀ hnpos, hnl]
    have e : 12000 * K * l ^ 6001 * l ^ 3000 = 4 * (3000 * K * l ^ 9001) := by
      rw [show 9001 = 6001 + 3000 by rfl, pow_add]; ring
    rw [e]
    linarith
  have hκQ : ∀ u ∈ Q, ∀ ρ : ℝ, 0 < ρ → (Q.filter fun a => dist a u = ρ).card ≤ κ := by
    intro u hu ρ hρ
    subst hQ
    exact pruned_circle hu hρ
  have hbad := bad_sum_le hW0 hW hp0.le hp1 hB0 hB hκQ
  -- rich pairs
  have hKl : K < l ^ 8 := by
    have h8 := hself 8 (by norm_num)
    have : K < M := by rw [hM]; linarith
    linarith
  have hRP : ((richPairs Q t).card : ℝ) ≤ K * l ^ 4872 := by
    refine card_richPairs_le_of_rich hl1 (by rw [ht]; exact hpos _)
      (fun Q D => hRich l Q D hl1) (by rw [← hnl]; exact hNn) ?_
    have e : l ^ 8 * l ^ 4872 = t * l ^ 900 := by
      rw [ht, ← pow_add, ← pow_add, show 8 + 4872 = 3980 + 900 by rfl]
    rw [← e]
    exact mul_lt_mul_of_pos_right hKl (pow_pos hl0 _)
  -- the five terms
  rw [hM] at hlM
  have T1 : p ^ 2 * ((richPairs Q t).card : ℝ) ≤ p * (l ^ 3000 / 80) :=
    term_le 1 2873 hpl hp0.le hRP (pow_cond 2873 127 (by norm_num) rfl hl1 (by linarith))
  have T2 : p ^ 3 * ((isos Q).card : ℝ) ≤ p * (l ^ 3000 / 80) :=
    term_le 2 2752 hpl hp0.le
      ((show ((isos Q).card : ℝ) ≤ (isos P).card by exact_mod_cast card_le_card (isos_mono hQP)).trans
        hTP) (pow_cond 2752 248 (by norm_num) rfl hl1 (by linarith))
  have T3 : p ^ 6 * (12 * W * (energySet Q).card) ≤ p * (l ^ 3000 / 80) := by
    refine term_le 5 2986 hpl hp0.le (C := 216000 * K ^ 2) ?_
      (pow_cond 2986 14 (by norm_num) rfl hl1 (by linarith))
    have h := mul_le_mul hWb hEQ' (Nat.cast_nonneg _) (mul_nonneg (by linarith) (hpos _))
    have e : (216000 * K ^ 2) * l ^ (1999 * 5 + 2986) =
        12 * ((6 * K * l ^ 3980) * (3000 * K * l ^ 9001)) := by
      rw [show 1999 * 5 + 2986 = 3980 + 9001 by rfl, pow_add]; ring
    rw [e, mul_assoc]
    linarith
  have T4 : p ^ 5 * (72 * (κ : ℝ) * (energySet Q).card) ≤ p * (l ^ 3000 / 80) := by
    refine term_le 4 2805 hpl hp0.le (C := 432000 * K) ?_
      (pow_cond 2805 195 (by norm_num) rfl hl1 (by linarith))
    have h := mul_le_mul hκ2 hEQ' (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hpos _))
    have e : (432000 * K) * l ^ (1999 * 4 + 2805) =
        72 * ((2 * l ^ 1800) * (3000 * K * l ^ 9001)) := by
      rw [show 1999 * 4 + 2805 = 1800 + 9001 by rfl, pow_add]; ring
    rw [e, mul_assoc]
    linarith
  have T5 : p ^ 9 * (64 * W * B * (energySet Q).card) ≤ p * (l ^ 3000 / 80) := by
    refine term_le 8 2990 hpl hp0.le (C := 13824000000 * K ^ 3) ?_
      (pow_cond 2990 10 (by norm_num) rfl hl1 (by linarith))
    have h1 := mul_le_mul hWb hBb hB0 (mul_nonneg (by linarith) (hpos _))
    have h := mul_le_mul h1 hEQ' (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (hpos _)) (mul_nonneg (by linarith) (hpos _)))
    have e : (13824000000 * K ^ 3) * l ^ (1999 * 8 + 2990) =
        64 * ((6 * K * l ^ 3980) * (12000 * K * l ^ 6001) * (3000 * K * l ^ 9001)) := by
      rw [show 1999 * 8 + 2990 = 3980 + 6001 + 9001 by rfl, pow_add, pow_add]; ring
    rw [e]
    have e2 : 64 * W * B * ((energySet Q).card : ℝ) = 64 * (W * B * (energySet Q).card) := by ring
    rw [e2]
    linarith
  have hbad' : ∑ X ∈ (system Q t).badSets, p ^ X.card ≤ p * (system Q t).verts.card / 4 := by
    show _ ≤ p * Q.card / 4
    refine hbad.trans ?_
    have e : p ^ 2 * ((richPairs Q t).card : ℝ) + p ^ 3 * (isos Q).card +
        (p ^ 6 * (12 * W) + p ^ 5 * (72 * κ) + p ^ 9 * (64 * W * B)) * (energySet Q).card =
        p ^ 2 * ((richPairs Q t).card : ℝ) + p ^ 3 * (isos Q).card +
          p ^ 6 * (12 * W * (energySet Q).card) + p ^ 5 * (72 * (κ : ℝ) * (energySet Q).card) +
          p ^ 9 * (64 * W * B * (energySet Q).card) := by ring
    rw [e]
    have : p * (l ^ 3000 / 4) ≤ p * Q.card := mul_le_mul_of_nonneg_left hN hp0.le
    linarith
  -- the 4-edges
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 192000 * K * l ^ 3 * log l := ⟨_, rfl⟩
  have hdl3 : l ^ 3 ≤ d := by
    have h1 : 1 ≤ 192000 * K * log l := by
      have : K ≤ K * log l := le_mul_of_one_le_right hK0 hlog1
      linarith
    have : l ^ 3 ≤ 192000 * K * log l * l ^ 3 := le_mul_of_one_le_left (hpos 3) h1
    rw [hd]; linarith
  have hd0 : 0 < d := lt_of_lt_of_le (pow_pos hl0 3) hdl3
  have hdD : D₀ ≤ d := hLD.trans (hlL.trans ((hself 3 (by norm_num)).trans hdl3))
  have hedge : ∑ _e ∈ (system Q t).edgesOf 4, p ^ 4 ≤ p * (system Q t).verts.card * d / 16 := by
    show _ ≤ p * Q.card * d / 16
    rw [sum_const, nsmul_eq_mul, edgesOf_four]
    have h1 : ((edges4 Q t).card : ℝ) ≤ 3000 * K * l ^ 9000 * log l :=
      (by exact_mod_cast card_edges4_le : ((edges4 Q t).card : ℝ) ≤ (energySet Q).card).trans
        (hEQ.trans hEP)
    have h2 : p ^ 4 * l ^ 9000 = p * l ^ 3003 := by
      have : p ^ 4 * l ^ 9000 = p * l ^ 3003 * (p * l ^ 1999) ^ 3 := by
        rw [mul_pow, show 9000 = 3003 + 1999 * 3 by rfl, pow_add, pow_mul]; ring
      rw [this, hpl, one_pow, mul_one]
    have h3 : p * (l ^ 3000 / 4) * d ≤ p * Q.card * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hp0.le) hd0.le
    have h4 : p * (l ^ 3000 / 4) * d / 16 = 3000 * K * log l * (p * l ^ 3003) := by
      rw [hd, show 3003 = 3000 + 3 by rfl, pow_add]; ring
    have h5 : ((edges4 Q t).card : ℝ) * p ^ 4 ≤ 3000 * K * log l * (p * l ^ 3003) := by
      rw [← h2]
      have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hp0.le 4)
      have e : 3000 * K * l ^ 9000 * log l * p ^ 4 = 3000 * K * log l * (p ^ 4 * l ^ 9000) := by
        ring
      linarith
    linarith
  obtain ⟨I, hI, hIc⟩ := hVW (system Q t) p d hp0 hp1 hdD hbad' hedge
  refine ⟨I, hI.1.trans hQP, hasDistinctDistances_of_indep hI, ?_⟩
  -- the size
  change c₀ * p * Q.card * (log d / d) ^ (1 / (3 : ℝ)) ≤ I.card at hIc
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (64000 * K) ^ (1 / (3 : ℝ)) := ⟨_, rfl⟩
  rw [← hs] at hs0 ⊢
  have hs3 : s ^ 3 = 64000 * K := by
    rw [hs, ← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have hb3 : (1 / (s * l)) ^ 3 ≤ log d / d := by
    have hlogd : 3 * log l ≤ log d := by
      have := log_le_log (pow_pos hl0 3) hdl3
      rwa [log_pow, Nat.cast_ofNat] at this
    have h12 : 0 < 64000 * K * l ^ 3 := mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hl0 3)
    rw [div_pow, one_pow, mul_pow, hs3, div_le_div_iff₀ h12 hd0, one_mul]
    have := mul_le_mul_of_nonneg_left hlogd h12.le
    calc d = 64000 * K * l ^ 3 * (3 * log l) := by rw [hd]; ring
      _ ≤ 64000 * K * l ^ 3 * log d := this
      _ = log d * (64000 * K * l ^ 3) := by ring
  have hcube : 1 / (s * l) ≤ (log d / d) ^ (1 / (3 : ℝ)) := by
    have hsl : 0 ≤ 1 / (s * l) := div_nonneg zero_le_one (mul_nonneg hs0.le hl0')
    have h0 : 0 ≤ (1 / (s * l)) ^ 3 := pow_nonneg hsl 3
    have := rpow_le_rpow h0 hb3 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rwa [← rpow_natCast, ← rpow_mul hsl, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      rpow_one] at this
  have hn13 : (P.card : ℝ) ^ (1 / 3 : ℝ) = l ^ 1000 := by
    rw [← hn, rpow_lam hn0 1000 _ (by norm_num), ← hl]
  rw [hn13]
  have hpl2 : p * l ^ 2999 = l ^ 1000 := by
    rw [show 2999 = 1999 + 1000 by rfl, pow_add, ← mul_assoc, hpl, one_mul]
  have hlog0 : 0 ≤ (log d / d) ^ (1 / (3 : ℝ)) :=
    rpow_nonneg (div_nonneg (log_nonneg ((one_le_pow₀ hl1).trans hdl3)) hd0.le) _
  calc c₀ / 4 / s * l ^ 1000 = c₀ * p * (l ^ 3000 / 4) * (1 / (s * l)) := by
        rw [← hpl2]; field_simp
    _ ≤ c₀ * p * Q.card * (log d / d) ^ (1 / (3 : ℝ)) := by
        apply mul_le_mul _ hcube (div_nonneg zero_le_one (mul_nonneg hs0.le hl0'))
          (mul_nonneg (mul_nonneg hc₀.le hp0.le) (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_left hN (mul_nonneg hc₀.le hp0.le)
    _ ≤ I.card := hIc

end LeanAportes.Erdos1208.Sidon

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

public import LeanAportes.Erdos1208.Incidence.Basic

@[expose] public section

/-! # Isosceles triangles from an incidence bound

If points and circles satisfy `I(P, C) ≤ K (|P|^{3/5} |C|^{4/5} + |P| + |C|)`, then a set of `n` points
spans `O(n^{9/4})` isosceles triangles (apex first, the two legs ordered). The triangles with apex `p`
and legs of length `r` are ordered pairs on the circle of center `p` and radius `r`; the circles with
more than `k` points number `O(n³/k⁵ + n/k)`, and a layer-cake sum with threshold `n^{1/4}` gives the
exponent. -/

namespace LeanAportes.Erdos1208.Incidence

open Finset Real

/-- Circles centered at a point of `P` through another point of `P`. -/
noncomputable def circlesOf (P : Finset Point) : Finset (Point × ℝ) :=
  P.offDiag.image fun x => (x.1, dist x.2 x.1)

/-- Isosceles triangles, apex first. -/
noncomputable def isoTriples (P : Finset Point) : Finset (Point × Point × Point) :=
  (P ×ˢ P.offDiag).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2

/-- Circles of `circlesOf P` with more than `k` points of `P`. -/
noncomputable def nRich (P : Finset Point) (k : ℕ) : ℕ :=
  ((circlesOf P).filter fun c => k < (onCircle P c).card).card

theorem mem_circlesOf {P : Finset Point} {c : Point × ℝ} (hc : c ∈ circlesOf P) :
    c.1 ∈ P ∧ 0 < c.2 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
  obtain ⟨h1, -, h3⟩ := mem_offDiag.mp hx
  exact ⟨h1, dist_pos.mpr (Ne.symm h3)⟩

theorem card_isoTriples_le (P : Finset Point) :
    ((isoTriples P).card : ℝ) ≤ ∑ c ∈ circlesOf P, ((onCircle P c).card : ℝ) ^ 2 := by
  classical
  have hmaps : ∀ t ∈ isoTriples P, (t.1, dist t.2.1 t.1) ∈ circlesOf P := by
    intro t ht
    obtain ⟨hmem, hne1, -, -⟩ := mem_filter.mp ht
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    exact mem_image.mpr ⟨(t.1, t.2.1), mem_offDiag.mpr ⟨h1, (mem_offDiag.mp h2).1, hne1⟩, rfl⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine sum_le_sum fun c hc => ?_
  have : ((isoTriples P).filter fun t => (t.1, dist t.2.1 t.1) = c).card ≤
      (onCircle P c ×ˢ onCircle P c).card := by
    refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2)) ?_ ?_
    · intro t ht
      obtain ⟨ht, hc'⟩ := mem_filter.mp ht
      obtain ⟨hmem, -, -, hd⟩ := mem_filter.mp ht
      obtain ⟨-, h2⟩ := mem_product.mp hmem
      obtain ⟨hq, hq', -⟩ := mem_offDiag.mp h2
      rw [← hc']
      refine mem_product.mpr ⟨?_, ?_⟩
      · exact mem_filter.mpr ⟨hq, rfl⟩
      · exact mem_filter.mpr ⟨hq', by
          show dist t.2.2 t.1 = dist t.2.1 t.1
          rw [dist_comm t.2.2, ← hd, dist_comm]⟩
    · intro t ht t' ht' h
      have e1 := congrArg Prod.fst (mem_filter.mp ht).2
      have e2 := congrArg Prod.fst (mem_filter.mp ht').2
      simp only [Prod.mk.injEq] at h e1 e2
      exact Prod.ext (e1.trans e2.symm) (Prod.ext h.1 h.2)
  rw [card_product, ← sq] at this
  exact_mod_cast this

theorem sum_card_onCircle_le (P : Finset Point) :
    (∑ c ∈ circlesOf P, ((onCircle P c).card : ℝ)) ≤ (P.card : ℝ) ^ 2 := by
  have h : ∑ c ∈ circlesOf P, (onCircle P c).card ≤ P.card ^ 2 := by
    rw [← incidences_eq_sum, incidences_eq_sum_points]
    calc ∑ p ∈ P, ((circlesOf P).filter fun c => dist p c.1 = c.2).card ≤ ∑ _p ∈ P, P.card := by
          refine sum_le_sum fun p _ => ?_
          refine card_le_card_of_injOn (fun c => c.1)
            (fun c hc => (mem_circlesOf (mem_filter.mp hc).1).1) ?_
          intro c hc c' hc' h
          have e := (mem_filter.mp hc).2
          have e' := (mem_filter.mp hc').2
          simp only at h
          exact Prod.ext h (by rw [← e, ← e', h])
      _ = P.card ^ 2 := by rw [sum_const, smul_eq_mul, sq]
  exact_mod_cast h

/-- Few circles are rich. -/
theorem card_rich_le {K : ℝ} (hK : 1 ≤ K) (P : Finset Point) (S : Finset (Point × ℝ))
    (hS : (incidences P S : ℝ) ≤
      K * ((P.card : ℝ) ^ (3 / 5 : ℝ) * (S.card : ℝ) ^ (4 / 5 : ℝ) + P.card + S.card))
    {k : ℝ} (hk : 2 * K ≤ k) (hrich : k * S.card ≤ incidences P S) :
    (S.card : ℝ) ≤ (4 * K) ^ 5 * (P.card : ℝ) ^ 3 / k ^ 5 + 4 * K * P.card / k := by
  have hk0 : 0 < k := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = S.card := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = P.card := ⟨_, rfl⟩
  rw [← hs, ← hn] at hS ⊢
  rw [← hs] at hrich
  have hs0 : 0 ≤ s := hs ▸ Nat.cast_nonneg _
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = s ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = n ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ rpow_nonneg hs0 _
  have hν0 : 0 ≤ ν := hν ▸ rpow_nonneg hn0 _
  have hsσ : s = σ ^ 5 := by rw [hσ, ← rpow_natCast, ← rpow_mul hs0]; norm_num
  have hnν : n = ν ^ 5 := by rw [hν, ← rpow_natCast, ← rpow_mul hn0]; norm_num
  have h45 : s ^ (4 / 5 : ℝ) = σ ^ 4 := by rw [hσ, ← rpow_natCast, ← rpow_mul hs0]; norm_num
  have h35 : n ^ (3 / 5 : ℝ) = ν ^ 3 := by rw [hν, ← rpow_natCast, ← rpow_mul hn0]; norm_num
  rw [h45, h35] at hS
  have hmain : k / 2 * s ≤ K * (ν ^ 3 * σ ^ 4) + K * n := by
    nlinarith [mul_nonneg (show 0 ≤ k / 2 - K by linarith) hs0]
  have hA0 : 0 ≤ (4 * K) ^ 5 * n ^ 3 / k ^ 5 :=
    div_nonneg (mul_nonneg (pow_nonneg (by linarith) 5) (pow_nonneg hn0 3)) (pow_nonneg hk0.le 5)
  have hB0 : 0 ≤ 4 * K * n / k := div_nonneg (mul_nonneg (by linarith) hn0) hk0.le
  rcases le_or_gt (K * n) (K * (ν ^ 3 * σ ^ 4)) with hA | hB
  · have h1 : k / 2 * σ ^ 5 ≤ 2 * K * ν ^ 3 * σ ^ 4 := by rw [← hsσ]; linarith
    have hσb : σ ≤ 4 * K * ν ^ 3 / k := by
      rcases hσ0.eq_or_lt with h | h
      · rw [← h]; exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hν0 3)) hk0.le
      · rw [le_div_iff₀ hk0]
        have h4 : 0 < σ ^ 4 := by positivity
        nlinarith
    have : s ≤ (4 * K) ^ 5 * n ^ 3 / k ^ 5 := by
      rw [hsσ, hnν]
      calc σ ^ 5 ≤ (4 * K * ν ^ 3 / k) ^ 5 := pow_le_pow_left₀ hσ0 hσb 5
        _ = (4 * K) ^ 5 * (ν ^ 5) ^ 3 / k ^ 5 := by rw [div_pow]; ring
    linarith
  · have : s ≤ 4 * K * n / k := by
      rw [le_div_iff₀ hk0]; linarith
    linarith

private theorem key (x : ℝ) (hx : x ≠ 0) (A B : ℝ) :
    2 * x * (A / x ^ 5 + B / x) = 2 * A * (1 / x ^ 4) + 2 * B := by
  field_simp

theorem sum_range_two_mul_add_one (m : ℕ) : ∑ k ∈ range m, (2 * (k : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Layer-cake summation over the levels of `f`. -/
theorem layer_cake {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) (hf : ∀ i ∈ s, f i ≤ n)
    (w : ℕ → ℝ) :
    ∑ i ∈ s, ∑ k ∈ range (f i), w k =
      ∑ k ∈ range n, w k * ((s.filter fun i => k < f i).card : ℝ) := by
  classical
  have h1 : ∀ i ∈ s, ∑ k ∈ range (f i), w k = ∑ k ∈ range n, if k < f i then w k else 0 := by
    intro i hi
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_range, mem_filter]
    have := hf i hi
    omega
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  ring

theorem sum_Ico_inv_pow_four_le {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (m : ℕ) :
    ∑ k ∈ Ico k₀ m, 1 / ((k : ℝ) + 1) ^ 4 ≤ 1 / (k₀ : ℝ) ^ 3 := by
  rcases le_or_gt m k₀ with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty]; positivity
  have key : ∀ m, k₀ ≤ m →
      ∑ k ∈ Ico k₀ m, 1 / ((k : ℝ) + 1) ^ 4 ≤ 1 / (k₀ : ℝ) ^ 3 - 1 / (m : ℝ) ^ 3 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hk₀.trans hm
      have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have hm0' : (m : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
      have e : 1 / (m : ℝ) ^ 3 - 1 / ((m : ℝ) + 1) ^ 3 - 1 / ((m : ℝ) + 1) ^ 4 =
          (2 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 4 * m + 1) / ((m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 4) := by
        field_simp
        ring
      have : 0 ≤ (2 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 4 * m + 1) /
          ((m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 4) := by positivity
      push_cast
      linarith
  have := key m h.le
  have : 0 ≤ 1 / (m : ℝ) ^ 3 := by positivity
  linarith

/-- **(c3) from (b0).** -/
theorem isosceles_le_of_incidences
    (hb0 : ∃ K : ℝ, ∀ (P : Finset Point) (C : Finset (Point × ℝ)), (∀ c ∈ C, 0 < c.2) →
      (incidences P C : ℝ) ≤
        K * ((P.card : ℝ) ^ (3 / 5 : ℝ) * (C.card : ℝ) ^ (4 / 5 : ℝ) + P.card + C.card)) :
    ∃ K : ℝ, ∀ P : Finset Point,
      (((P ×ˢ P.offDiag).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
          dist t.1 t.2.1 = dist t.1 t.2.2).card : ℝ) ≤ K * (P.card : ℝ) ^ (9 / 4 : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := hb0
  obtain ⟨K, hK1, hb⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Finset Point) (C : Finset (Point × ℝ)),
      (∀ c ∈ C, 0 < c.2) → (incidences P C : ℝ) ≤
        K * ((P.card : ℝ) ^ (3 / 5 : ℝ) * (C.card : ℝ) ^ (4 / 5 : ℝ) + P.card + C.card) :=
    ⟨max K₀ 1, le_max_right _ _, fun P C hC =>
      (hK₀ P C hC).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hc5 : 0 ≤ 2 * (4 * K) ^ 5 := mul_nonneg (by norm_num) (pow_nonneg (by linarith) 5)
  refine ⟨12 * K + 4 + 2 * (4 * K) ^ 5, fun P => ?_⟩
  change ((isoTriples P).card : ℝ) ≤ _
  have hn0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · have hP : P = ∅ := card_eq_zero.mp h0
    have : (isoTriples P).card = 0 := by simp [isoTriples, hP]
    rw [this, Nat.cast_zero]
    exact mul_nonneg (by linarith) (rpow_nonneg hn0 _)
  have hkn : ∀ c ∈ circlesOf P, (onCircle P c).card ≤ P.card := fun c _ =>
    card_le_card (filter_subset _ _)
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (P.card : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hn1 : (1 : ℝ) ≤ P.card := by exact_mod_cast hpos
  have hν1 : 1 ≤ ν := hν ▸ one_le_rpow hn1 (by norm_num)
  have hnν : (P.card : ℝ) = ν ^ 4 := by rw [hν, ← rpow_natCast, ← rpow_mul hn0]; norm_num
  have h94 : (P.card : ℝ) ^ (9 / 4 : ℝ) = ν ^ 9 := by
    rw [hν, ← rpow_natCast, ← rpow_mul hn0]; norm_num
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈max (2 * K) ν⌉₊ := ⟨_, rfl⟩
  have hk₀a : max (2 * K) ν ≤ k₀ := hk₀ ▸ Nat.le_ceil _
  have hk₀b : (k₀ : ℝ) ≤ 2 * K + ν + 1 := by
    have := Nat.ceil_lt_add_one (le_max_of_le_right (by linarith) : (0 : ℝ) ≤ max (2 * K) ν)
    rw [← hk₀] at this
    have : max (2 * K) ν ≤ 2 * K + ν := max_le (by linarith) (by linarith)
    linarith
  have hk₀K : 2 * K ≤ k₀ := (le_max_left _ _).trans hk₀a
  have hk₀ν : ν ≤ k₀ := (le_max_right _ _).trans hk₀a
  have hk₀1 : 1 ≤ k₀ := by exact_mod_cast (show (1 : ℝ) ≤ k₀ by linarith)
  -- layer cake
  have hsq : ∑ c ∈ circlesOf P, ((onCircle P c).card : ℝ) ^ 2 =
      ∑ k ∈ range P.card, (2 * (k : ℝ) + 1) * (nRich P k : ℝ) := by
    calc ∑ c ∈ circlesOf P, ((onCircle P c).card : ℝ) ^ 2 =
          ∑ c ∈ circlesOf P, ∑ k ∈ range (onCircle P c).card, (2 * (k : ℝ) + 1) :=
          sum_congr rfl fun c _ => (sum_range_two_mul_add_one _).symm
      _ = _ := layer_cake (circlesOf P) (fun c => (onCircle P c).card) P.card hkn
          (fun k => 2 * (k : ℝ) + 1)
  have hlin : ∑ c ∈ circlesOf P, ((onCircle P c).card : ℝ) =
      ∑ k ∈ range P.card, (nRich P k : ℝ) := by
    calc ∑ c ∈ circlesOf P, ((onCircle P c).card : ℝ) =
          ∑ c ∈ circlesOf P, ∑ k ∈ range (onCircle P c).card, (1 : ℝ) := by simp
      _ = ∑ k ∈ range P.card, (1 : ℝ) * (nRich P k : ℝ) :=
          layer_cake (circlesOf P) (fun c => (onCircle P c).card) P.card hkn (fun _ => (1 : ℝ))
      _ = _ := by simp
  have hT := card_isoTriples_le P
  rw [hsq, ← sum_filter_add_sum_filter_not (range P.card) (fun k => k < k₀)] at hT
  -- low levels
  have hP1 : ∑ k ∈ (range P.card).filter (fun k => k < k₀), (2 * (k : ℝ) + 1) * nRich P k ≤
      2 * k₀ * (P.card : ℝ) ^ 2 := by
    calc _ ≤ ∑ k ∈ (range P.card).filter (fun k => k < k₀), 2 * (k₀ : ℝ) * nRich P k := by
          refine sum_le_sum fun k hk => ?_
          have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Nat.succ_le_of_lt (mem_filter.mp hk).2
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ range P.card, 2 * (k₀ : ℝ) * nRich P k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => by positivity
      _ = 2 * k₀ * ∑ c ∈ circlesOf P, ((onCircle P c).card : ℝ) := by rw [← mul_sum, hlin]
      _ ≤ 2 * k₀ * (P.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_card_onCircle_le P) (by positivity)
  -- high levels
  have hrich : ∀ k : ℕ, k₀ ≤ k → (nRich P k : ℝ) ≤
      (4 * K) ^ 5 * (P.card : ℝ) ^ 3 / ((k : ℝ) + 1) ^ 5 + 4 * K * P.card / ((k : ℝ) + 1) := by
    intro k hk
    have hSpos : ∀ c ∈ (circlesOf P).filter fun c => k < (onCircle P c).card, 0 < c.2 :=
      fun c hc => (mem_circlesOf (mem_filter.mp hc).1).2
    refine card_rich_le hK1 P _ (hb P _ hSpos) ?_ ?_
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · rw [incidences_eq_sum]
      push_cast
      calc ((k : ℝ) + 1) * (((circlesOf P).filter fun c => k < (onCircle P c).card).card : ℝ) =
            ∑ c ∈ (circlesOf P).filter fun c => k < (onCircle P c).card, ((k : ℝ) + 1) := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun c hc => by
            exact_mod_cast Nat.succ_le_of_lt (mem_filter.mp hc).2
  have hIco : (range P.card).filter (fun k => ¬ k < k₀) = Ico k₀ P.card := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  have hP2 : ∑ k ∈ (range P.card).filter (fun k => ¬ k < k₀), (2 * (k : ℝ) + 1) * nRich P k ≤
      2 * (4 * K) ^ 5 * (P.card : ℝ) ^ 3 / (k₀ : ℝ) ^ 3 + 8 * K * (P.card : ℝ) ^ 2 := by
    rw [hIco]
    calc _ ≤ ∑ k ∈ Ico k₀ P.card,
          (2 * (4 * K) ^ 5 * (P.card : ℝ) ^ 3 * (1 / ((k : ℝ) + 1) ^ 4) + 8 * K * P.card) := by
          refine sum_le_sum fun k hk => ?_
          have h := hrich k (mem_Ico.mp hk).1
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          calc (2 * (k : ℝ) + 1) * nRich P k ≤ (2 * ((k : ℝ) + 1)) * nRich P k :=
                mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
            _ ≤ (2 * ((k : ℝ) + 1)) * ((4 * K) ^ 5 * (P.card : ℝ) ^ 3 / ((k : ℝ) + 1) ^ 5 +
                4 * K * P.card / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
            _ = _ := by rw [key _ hk1]; ring
      _ = 2 * (4 * K) ^ 5 * (P.card : ℝ) ^ 3 * ∑ k ∈ Ico k₀ P.card, 1 / ((k : ℝ) + 1) ^ 4 +
            ((Ico k₀ P.card).card : ℝ) * (8 * K * P.card) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ 2 * (4 * K) ^ 5 * (P.card : ℝ) ^ 3 * (1 / (k₀ : ℝ) ^ 3) + P.card * (8 * K * P.card) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (sum_Ico_inv_pow_four_le hk₀1 _)
            (mul_nonneg hc5 (pow_nonneg hn0 3))) (mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (by linarith) hn0))
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
      _ = _ := by ring
  have hT' : ((isoTriples P).card : ℝ) ≤ 2 * k₀ * (P.card : ℝ) ^ 2 +
      (2 * (4 * K) ^ 5 * (P.card : ℝ) ^ 3 / (k₀ : ℝ) ^ 3 + 8 * K * (P.card : ℝ) ^ 2) := by
    linarith
  rw [h94]
  rw [hnν] at hT'
  have hν0 : 0 ≤ ν := by linarith
  have h8 : ν ^ 8 ≤ ν ^ 9 := pow_le_pow_right₀ hν1 (by norm_num)
  have hν8 : 0 ≤ ν ^ 8 := pow_nonneg hν0 8
  have hA : 2 * (k₀ : ℝ) * (ν ^ 4) ^ 2 ≤ (4 * K + 4) * ν ^ 9 := by
    have e : (ν ^ 4) ^ 2 = ν ^ 8 := by ring
    rw [e]
    have h1 : 2 * (k₀ : ℝ) * ν ^ 8 ≤ 2 * (2 * K + ν + 1) * ν ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) hν8
    have h2 : (4 * K + 2) * ν ^ 8 ≤ (4 * K + 2) * ν ^ 9 :=
      mul_le_mul_of_nonneg_left h8 (by linarith)
    have e2 : 2 * (2 * K + ν + 1) * ν ^ 8 = (4 * K + 2) * ν ^ 8 + 2 * ν ^ 9 := by ring
    linarith
  have hB : 2 * (4 * K) ^ 5 * (ν ^ 4) ^ 3 / (k₀ : ℝ) ^ 3 ≤ 2 * (4 * K) ^ 5 * ν ^ 9 := by
    have h3 : ν ^ 3 ≤ (k₀ : ℝ) ^ 3 := pow_le_pow_left₀ hν0 hk₀ν 3
    have hν3 : 0 < ν ^ 3 := pow_pos (by linarith) 3
    calc 2 * (4 * K) ^ 5 * (ν ^ 4) ^ 3 / (k₀ : ℝ) ^ 3 =
          2 * (4 * K) ^ 5 * (ν ^ 12 / (k₀ : ℝ) ^ 3) := by ring
      _ ≤ 2 * (4 * K) ^ 5 * (ν ^ 12 / ν ^ 3) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg hν0 12) hν3 h3) hc5
      _ = 2 * (4 * K) ^ 5 * ν ^ 9 := by
          congr 1; rw [div_eq_iff hν3.ne']; ring
  have hC : 8 * K * (ν ^ 4) ^ 2 ≤ 8 * K * ν ^ 9 := by
    have e : (ν ^ 4) ^ 2 = ν ^ 8 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h8 (by linarith)
  have e : (12 * K + 4 + 2 * (4 * K) ^ 5) * ν ^ 9 =
      (4 * K + 4) * ν ^ 9 + 2 * (4 * K) ^ 5 * ν ^ 9 + 8 * K * ν ^ 9 := by ring
  linarith

end LeanAportes.Erdos1208.Incidence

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

/-! # Random subsets as weighted sums

A random subset `S` of a finite set `U`, each element kept independently with probability `p`, is
written as the weighted sum `∑ S ∈ U.powerset, wP U p S * F S`. The weights add up to `1`, a fixed
subset `A ⊆ U` is contained in `S` with weight `p ^ A.card`, and some `S` is at least the
average. -/

namespace LeanAportes.Furedi589

open Finset

variable {V : Type*} [DecidableEq V]

/-- Weight of `S ⊆ U` when each element of `U` is kept with probability `p`. -/
noncomputable def wP (U : Finset V) (p : ℝ) (S : Finset V) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

omit [DecidableEq V] in
theorem wP_nonneg {U : Finset V} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset V) :
    0 ≤ wP U p S := by
  unfold wP
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- A fixed subset `A ⊆ U` lies in the random subset with weight `p ^ A.card`. -/
theorem sum_wP_ind (U A : Finset V) (hA : A ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset, wP U p S * (if A ⊆ S then 1 else 0) = p ^ A.card := by
  have key := Finset.prod_add (fun _ : V => p) (fun u => if u ∈ A then (0 : ℝ) else 1 - p) U
  have hL : ∏ u ∈ U, (p + if u ∈ A then (0 : ℝ) else 1 - p) = p ^ A.card := by
    have : ∀ u ∈ U, (p + if u ∈ A then (0 : ℝ) else 1 - p) = if u ∈ A then p else 1 := by
      intro u _
      split_ifs <;> ring
    rw [prod_congr rfl this, prod_ite_mem, inter_eq_right.mpr hA, prod_const]
  rw [hL] at key
  rw [key]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  unfold wP
  rw [prod_const]
  by_cases hAS : A ⊆ S
  · rw [if_pos hAS, mul_one]
    have : ∀ u ∈ U \ S, (if u ∈ A then (0 : ℝ) else 1 - p) = 1 - p := by
      intro u hu
      rw [mem_sdiff] at hu
      rw [if_neg fun h => hu.2 (hAS h)]
    rw [prod_congr rfl this, prod_const, card_sdiff_of_subset hS]
  · rw [if_neg hAS, mul_zero]
    obtain ⟨a, haA, haS⟩ := not_subset.mp hAS
    rw [prod_eq_zero (mem_sdiff.mpr ⟨hA haA, haS⟩) (by rw [if_pos haA]), mul_zero]

theorem sum_wP (U : Finset V) (p : ℝ) : ∑ S ∈ U.powerset, wP U p S = 1 := by
  have h := sum_wP_ind U ∅ (empty_subset U) p
  simpa using h

/-- Some subset is at least the weighted average. -/
theorem exists_ge_avg (U : Finset V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset V → ℝ) :
    ∃ S ⊆ U, ∑ T ∈ U.powerset, wP U p T * F T ≤ F S := by
  obtain ⟨S, hS, hmax⟩ := exists_max_image U.powerset F ⟨∅, empty_mem_powerset U⟩
  refine ⟨S, mem_powerset.mp hS, ?_⟩
  calc ∑ T ∈ U.powerset, wP U p T * F T ≤ ∑ T ∈ U.powerset, wP U p T * F S :=
        sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hmax T hT) (wP_nonneg hp0 hp1 T)
    _ = F S := by rw [← sum_mul, sum_wP, one_mul]

/-- Averages of counts: a family `𝒜` of subsets of `U` has, on average, `∑ A ∈ 𝒜, p ^ A.card`
members inside the random subset. -/
theorem sum_wP_count (U : Finset V) (𝒜 : Finset (Finset V)) (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset, wP U p S * ((𝒜.filter (· ⊆ S)).card : ℝ) = ∑ A ∈ 𝒜, p ^ A.card := by
  have : ∀ S ∈ U.powerset, wP U p S * ((𝒜.filter (· ⊆ S)).card : ℝ) =
      ∑ A ∈ 𝒜, wP U p S * (if A ⊆ S then 1 else 0) := by
    intro S _
    rw [← mul_sum, card_filter, Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl this, sum_comm]
  exact sum_congr rfl fun A hA => sum_wP_ind U A (h𝒜 A hA) p

/-- The random subset has `p * U.card` elements on average. -/
theorem sum_wP_card (U : Finset V) (p : ℝ) :
    ∑ S ∈ U.powerset, wP U p S * (S.card : ℝ) = p * U.card := by
  have h := sum_wP_count U (U.image ({·})) (by
    intro A hA
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hA
    exact singleton_subset_iff.mpr hu) p
  have hc : ∀ S ∈ U.powerset, ((U.image ({·})).filter (· ⊆ S)).card = S.card := by
    intro S hS
    rw [mem_powerset] at hS
    rw [show (U.image ({·})).filter (· ⊆ S) = S.image ({·}) by
      ext A
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨u, _, rfl⟩, h⟩
        exact ⟨u, singleton_subset_iff.mp h, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hS hu, rfl⟩, singleton_subset_iff.mpr hu⟩]
    exact card_image_of_injective _ singleton_injective
  rw [sum_congr rfl fun S hS => by rw [hc S hS]] at h
  rw [h, sum_image (fun _ _ _ _ h => singleton_injective h)]
  simp [card_singleton, mul_comm]

end LeanAportes.Furedi589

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

public import LeanAportes.QuadraticMatchings.Fib

@[expose] public section

/-! A greedy independent set (the bound of Caro and Wei with the inequality of Cauchy and
Schwarz): a graph with `u` vertices and `p` edges has an independent set of size `k` whenever
`(k - 1)(u + 2p) < u²`. -/

open Finset

namespace LeanAportes.QuadraticMatchings

variable {α : Type*} [DecidableEq α]

lemma caro_wei_step (u a b S S' k : ℤ) (hab : a ≤ b) (hau : a ≤ u) (ha : 1 ≤ a)
    (hS : u * b ≤ S) (hS' : S' ≤ S - a * b) (hS'0 : u - a ≤ S') (hk : 1 ≤ k) (hkS : k * S < u ^ 2) :
    (k - 1) * S' < (u - a) ^ 2 := by
  have hb : 1 ≤ b := by linarith
  have hu : 1 ≤ u := by linarith
  have hSpos : 0 < S := by nlinarith
  have hclaim : (u ^ 2 - S) * (S - a * b) ≤ (u - a) ^ 2 * S := by
    have ht : 0 ≤ S - u * b := by linarith
    have e : (u - a) ^ 2 * S - (u ^ 2 - S) * (S - a * b) =
        u * b * (u - a) * (b - a) + (S - u * b) * (b - a) * (2 * u - a) + (S - u * b) ^ 2 := by ring
    have h1 : 0 ≤ u * b * (u - a) * (b - a) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      linarith
    have h2 : 0 ≤ (S - u * b) * (b - a) * (2 * u - a) :=
      mul_nonneg (mul_nonneg ht (by linarith)) (by linarith)
    nlinarith [sq_nonneg (S - u * b)]
  rcases lt_or_eq_of_le (show a * b ≤ S by nlinarith) with hlt | heq
  · have hpos : 0 < S - a * b := by linarith
    have h1 : (k - 1) * S' ≤ (k - 1) * (S - a * b) := mul_le_mul_of_nonneg_left hS' (by linarith)
    have h2 : (k - 1) * S * (S - a * b) < (u ^ 2 - S) * (S - a * b) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    have h3 : (k - 1) * (S - a * b) * S < (u - a) ^ 2 * S := by nlinarith
    have h4 : (k - 1) * (S - a * b) < (u - a) ^ 2 := lt_of_mul_lt_mul_right h3 hSpos.le
    linarith
  · exfalso
    have hua : u = a := by nlinarith
    subst hua
    nlinarith

/-- The double count of degrees. -/
lemma sum_deg (W : Finset α) (E : Finset (Finset α)) (hE : ∀ e ∈ E, e ⊆ W ∧ #e = 2) :
    ∑ w ∈ W, #(E.filter (w ∈ ·)) = 2 * #E := by
  simp_rw [card_filter]
  rw [sum_comm]
  rw [card_eq_sum_ones, mul_sum, mul_one]
  apply sum_congr rfl
  intro e he
  rw [← card_filter, show W.filter (· ∈ e) = e from ?_, (hE e he).2]
  ext x
  simp only [mem_filter, and_iff_right_iff_imp]
  exact fun hx => (hE e he).1 hx

theorem indep_greedy : ∀ (k : ℕ) (W : Finset α) (E : Finset (Finset α)),
    (∀ e ∈ E, e ⊆ W ∧ #e = 2) →
    (k = 0 ∨ ((k : ℤ) - 1) * (#W + 2 * #E) < (#W : ℤ) ^ 2) →
    ∃ I ⊆ W, k ≤ #I ∧ ∀ e ∈ E, ¬ e ⊆ I := by
  intro k
  induction k with
  | zero =>
    intro W E hE _
    refine ⟨∅, empty_subset _, le_refl _, fun e he hsub => ?_⟩
    have := card_le_card hsub
    rw [(hE e he).2] at this; simp at this
  | succ k ih =>
    intro W E hE hk
    have hk' : (k : ℤ) * (#W + 2 * #E) < (#W : ℤ) ^ 2 := by
      rcases hk with h | h
      · omega
      · push_cast at h; linarith
    have hWne : W.Nonempty := by
      rw [← card_pos]
      by_contra h0
      have : #W = 0 := by omega
      rw [this] at hk'
      push_cast at hk'
      nlinarith
    obtain ⟨v, hvW, hvmin⟩ := exists_min_image W (fun w => #(E.filter (w ∈ ·))) hWne
    set d := #(E.filter (v ∈ ·)) with hd
    set N := insert v ((E.filter (v ∈ ·)).biUnion (fun e => e.erase v)) with hN
    have hNW : N ⊆ W := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hvW
      · obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
        exact (hE e (mem_filter.mp he).1).1 (mem_of_mem_erase hxe)
    have hvN : v ∈ N := mem_insert_self _ _
    have haN : #N ≤ d + 1 := by
      calc #N ≤ #((E.filter (v ∈ ·)).biUnion (fun e => e.erase v)) + 1 := card_insert_le _ _
        _ ≤ (∑ e ∈ E.filter (v ∈ ·), #(e.erase v)) + 1 := by
            gcongr; exact card_biUnion_le
        _ = d + 1 := by
            congr 1
            rw [hd, card_eq_sum_ones]
            apply sum_congr rfl
            intro e he
            rw [card_erase_of_mem (mem_filter.mp he).2, (hE e (mem_filter.mp he).1).2]
    set W' := W \ N with hW'
    set E' := E.filter (· ⊆ W') with hE'
    have hE'p : ∀ e ∈ E', e ⊆ W' ∧ #e = 2 :=
      fun e he => ⟨(mem_filter.mp he).2, (hE e (mem_filter.mp he).1).2⟩
    have hcW' : #W' = #W - #N := card_sdiff_of_subset hNW
    have hNle : #N ≤ #W := card_le_card hNW
    have h1N : 1 ≤ #N := card_pos.mpr ⟨v, hvN⟩
    -- the degrees
    have hdu : d * #W ≤ 2 * #E := by
      rw [← sum_deg W E hE]
      calc d * #W = ∑ _w ∈ W, d := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum (fun w hw => hvmin w hw)
    have hdN : #N * d ≤ 2 * (#E - #E') := by
      have hsum : ∑ w ∈ N, #(E.filter (w ∈ ·)) = ∑ e ∈ E, #(e ∩ N) := by
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        rw [← card_filter]
        congr 1
        ext x; simp [and_comm]
      have h1 : #N * d ≤ ∑ w ∈ N, #(E.filter (w ∈ ·)) := by
        calc #N * d = ∑ _w ∈ N, d := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum (fun w hw => hvmin w (hNW hw))
      have h2 : ∑ e ∈ E, #(e ∩ N) ≤ ∑ e ∈ E, (if e ∈ E' then 0 else 2) := by
        apply sum_le_sum
        intro e he
        split_ifs with h
        · apply Nat.le_of_eq
          rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
          exact Finset.disjoint_of_subset_left (mem_filter.mp h).2 sdiff_disjoint
        · rw [← (hE e he).2]; exact card_le_card inter_subset_left
      have h3 : ∑ e ∈ E, (if e ∈ E' then 0 else 2) = 2 * (#E - #E') := by
        rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_comm]
        congr 1
        rw [show E.filter (fun e => e ∉ E') = E \ E' from ?_, card_sdiff_of_subset (filter_subset _ _)]
        ext e; simp
      omega
    have hE'le : #E' ≤ #E := card_le_card (filter_subset _ _)
    obtain ⟨I', hI'W, hI'k, hI'⟩ := ih W' E' hE'p (by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · exact Or.inl h0
      · right
        have := caro_wei_step (#W : ℤ) (#N : ℤ) ((d : ℤ) + 1) ((#W : ℤ) + 2 * #E)
          ((#W' : ℤ) + 2 * #E') (k : ℤ) (by exact_mod_cast haN) (by exact_mod_cast hNle)
          (by exact_mod_cast h1N) (by nlinarith [hdu])
          (by
            have : (#W' : ℤ) = #W - #N := by rw [hcW']; push_cast [hNle]; ring
            have h' : ((#N * d : ℕ) : ℤ) ≤ 2 * ((#E : ℤ) - #E') := by
              have := hdN; push_cast [hE'le] at this ⊢; exact_mod_cast this
            push_cast at h'
            rw [this]; nlinarith)
          (by
            have : (#W' : ℤ) = #W - #N := by rw [hcW']; push_cast [hNle]; ring
            rw [this]; linarith [show (0 : ℤ) ≤ #E' from by positivity])
          (by exact_mod_cast hpos) hk'
        have hW'z : (#W' : ℤ) = #W - #N := by rw [hcW']; push_cast [hNle]; ring
        rw [hW'z] at this ⊢; exact this)
    refine ⟨insert v I', ?_, ?_, ?_⟩
    · exact insert_subset hvW (hI'W.trans sdiff_subset)
    · have hvI : v ∉ I' := fun h => (mem_sdiff.mp (hI'W h)).2 hvN
      rw [card_insert_of_notMem hvI]; omega
    · intro e he hsub
      by_cases hve : v ∈ e
      · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (hE e he).2
        have hother : ∃ w ∈ ({x, y} : Finset α), w ≠ v := by
          by_cases hxv : x = v
          · exact ⟨y, by simp, fun h => hxy (hxv.trans h.symm)⟩
          · exact ⟨x, by simp, hxv⟩
        obtain ⟨w, hw, hwv⟩ := hother
        have hwN : w ∈ N := mem_insert_of_mem (mem_biUnion.mpr
          ⟨{x, y}, mem_filter.mpr ⟨he, hve⟩, mem_erase.mpr ⟨hwv, hw⟩⟩)
        rcases mem_insert.mp (hsub hw) with h | h
        · exact hwv h
        · exact (mem_sdiff.mp (hI'W h)).2 hwN
      · have hsub' : e ⊆ I' := by
          intro x hx
          rcases mem_insert.mp (hsub hx) with rfl | h
          · exact absurd hx hve
          · exact h
        exact hI' e (mem_filter.mpr ⟨he, hsub'.trans hI'W⟩) hsub'

end LeanAportes.QuadraticMatchings

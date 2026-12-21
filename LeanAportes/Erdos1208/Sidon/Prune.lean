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

public import LeanAportes.Erdos1208.Sidon.Counts
public import LeanAportes.Erdos1208.Incidence.Isosceles

@[expose] public section

/-! # Pruning

Remove from `P` the points with more than four times the average number of isosceles triangles with
that apex, those with more than four times the average number of energy quadruples starting there, and
the centers of the circles with more than `κ` points. What remains has at least `|P|/2 - #centers`
points. -/

namespace LeanAportes.Erdos1208.Sidon

open Finset Real

/-- Markov's inequality for a finite sum. -/
theorem card_filter_gt_avg_le (P : Finset Point) (f : Point → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) :
    ((P.filter fun x => 4 * (∑ y ∈ P, f y) / P.card < f x).card : ℝ) ≤ P.card / 4 := by
  set B := P.filter fun x => 4 * (∑ y ∈ P, f y) / P.card < f x
  set s := ∑ y ∈ P, f y
  have hs0 : 0 ≤ s := sum_nonneg hf
  have h1 : ∑ x ∈ B, f x ≤ s :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hf x hx
  rcases hs0.eq_or_lt with h0 | hpos
  · have : B = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hxP, hlt⟩ := mem_filter.mp hx
      have : f x ≤ s := single_le_sum hf hxP
      have h0' : ∑ y ∈ P, f y = 0 := h0.symm
      rw [h0'] at hlt
      simp at hlt
      linarith
    rw [this, card_empty, Nat.cast_zero]
    positivity
  · have hn : (0 : ℝ) < P.card := by
      rcases P.eq_empty_or_nonempty with he | hne
      · rw [show s = 0 by simp [s, he]] at hpos; exact absurd hpos (lt_irrefl _)
      · exact_mod_cast hne.card_pos
    have h2 : ∑ _x ∈ B, 4 * s / P.card ≤ ∑ x ∈ B, f x :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : (B.card : ℝ) * (4 * s / P.card) ≤ s := h2.trans h1
    have h4 : (B.card : ℝ) * (4 * s) ≤ s * P.card := by
      rw [mul_div_assoc', div_le_iff₀ hn] at h3; linarith
    have h5 : (B.card : ℝ) * 4 ≤ P.card := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h hpos
      nlinarith
    linarith

theorem sum_isoAt (P : Finset Point) : ∑ x ∈ P, (isoAt P x : ℝ) = (isos P).card := by
  rw [card_eq_sum_card_fiberwise (s := isos P) (f := fun s => s.1) (t := P)
    (fun s hs => (mem_product.mp (mem_filter.mp hs).1).1)]
  push_cast; rfl

theorem sum_energyAt (P : Finset Point) : ∑ x ∈ P, (energyAt P x : ℝ) = (energySet P).card := by
  rw [card_eq_sum_card_fiberwise (s := energySet P) (f := fun z => z.1.1) (t := P)
    (fun z hz => (mem_offDiag.mp (mem_product.mp (mem_filter.mp hz).1).1).1)]
  push_cast; rfl

theorem isos_mono {Q P : Finset Point} (h : Q ⊆ P) : isos Q ⊆ isos P := by
  intro s hs
  simp only [isos, mem_filter, mem_product, mem_offDiag] at hs ⊢
  exact ⟨⟨h hs.1.1, h hs.1.2.1, h hs.1.2.2.1, hs.1.2.2.2⟩, hs.2⟩

theorem energySet_mono {Q P : Finset Point} (h : Q ⊆ P) : energySet Q ⊆ energySet P := by
  intro z hz
  simp only [energySet, mem_filter, mem_product, mem_offDiag] at hz ⊢
  exact ⟨⟨⟨h hz.1.1.1, h hz.1.1.2.1, hz.1.1.2.2⟩, ⟨h hz.1.2.1, h hz.1.2.2.1, hz.1.2.2.2⟩⟩, hz.2⟩

theorem isoAt_mono {Q P : Finset Point} (h : Q ⊆ P) (x : Point) : isoAt Q x ≤ isoAt P x :=
  card_le_card (filter_subset_filter _ (isos_mono h))

theorem energyAt_mono {Q P : Finset Point} (h : Q ⊆ P) (x : Point) :
    energyAt Q x ≤ energyAt P x :=
  card_le_card (filter_subset_filter _ (energySet_mono h))

/-- Centers of the circles of `P` with more than `κ` points of `P`. -/
noncomputable def richCenters (P : Finset Point) (κ : ℕ) : Finset Point :=
  ((Incidence.circlesOf P).filter fun c => κ < (Incidence.onCircle P c).card).image Prod.fst

/-- The pruned set. -/
noncomputable def pruned (P : Finset Point) (κ : ℕ) : Finset Point :=
  P.filter fun x => (isoAt P x : ℝ) ≤ 4 * (isos P).card / P.card ∧
    (energyAt P x : ℝ) ≤ 4 * (energySet P).card / P.card ∧ x ∉ richCenters P κ

theorem pruned_subset (P : Finset Point) (κ : ℕ) : pruned P κ ⊆ P := filter_subset _ _

theorem card_pruned (P : Finset Point) (κ : ℕ) :
    (P.card : ℝ) / 2 - (richCenters P κ).card ≤ (pruned P κ).card := by
  set B1 := P.filter fun x => 4 * (∑ y ∈ P, (isoAt P y : ℝ)) / P.card < isoAt P x
  set B2 := P.filter fun x => 4 * (∑ y ∈ P, (energyAt P y : ℝ)) / P.card < energyAt P x
  have h1 := card_filter_gt_avg_le P (fun x => (isoAt P x : ℝ)) fun x _ => Nat.cast_nonneg _
  have h2 := card_filter_gt_avg_le P (fun x => (energyAt P x : ℝ)) fun x _ => Nat.cast_nonneg _
  rw [sum_isoAt] at h1
  rw [sum_energyAt] at h2
  have hsub : P ⊆ pruned P κ ∪ B1 ∪ B2 ∪ richCenters P κ := by
    intro x hx
    simp only [pruned, B1, B2, mem_union, mem_filter, sum_isoAt, sum_energyAt]
    by_cases ha : (isoAt P x : ℝ) ≤ 4 * (isos P).card / P.card
    · by_cases hb : (energyAt P x : ℝ) ≤ 4 * (energySet P).card / P.card
      · by_cases hc : x ∈ richCenters P κ
        · exact Or.inr hc
        · exact Or.inl (Or.inl (Or.inl ⟨hx, ha, hb, hc⟩))
      · exact Or.inl (Or.inr ⟨hx, lt_of_not_ge hb⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hx, lt_of_not_ge ha⟩))
  have h3 := card_le_card hsub
  have h4 : (pruned P κ ∪ B1 ∪ B2 ∪ richCenters P κ).card ≤
      (pruned P κ).card + B1.card + B2.card + (richCenters P κ).card := by
    calc _ ≤ (pruned P κ ∪ B1 ∪ B2).card + (richCenters P κ).card := card_union_le _ _
      _ ≤ (pruned P κ ∪ B1).card + B2.card + (richCenters P κ).card := by
          gcongr; exact card_union_le _ _
      _ ≤ _ := by gcongr; exact card_union_le _ _
  have h5 : (P.card : ℝ) ≤ (pruned P κ).card + B1.card + B2.card + (richCenters P κ).card := by
    exact_mod_cast h3.trans h4
  simp only [B1, B2, sum_isoAt, sum_energyAt] at h5
  linarith

theorem pruned_iso {P : Finset Point} {κ : ℕ} {x : Point} (hx : x ∈ pruned P κ) :
    (isoAt (pruned P κ) x : ℝ) ≤ 4 * (isos P).card / P.card :=
  le_trans (by exact_mod_cast isoAt_mono (pruned_subset P κ) x) (mem_filter.mp hx).2.1

theorem pruned_energy {P : Finset Point} {κ : ℕ} {x : Point} (hx : x ∈ pruned P κ) :
    (energyAt (pruned P κ) x : ℝ) ≤ 4 * (energySet P).card / P.card :=
  le_trans (by exact_mod_cast energyAt_mono (pruned_subset P κ) x) (mem_filter.mp hx).2.2.1

theorem pruned_circle {P : Finset Point} {κ : ℕ} {u : Point} (hu : u ∈ pruned P κ) {ρ : ℝ}
    (hρ : 0 < ρ) : ((pruned P κ).filter fun a => dist a u = ρ).card ≤ κ := by
  obtain ⟨huP, -, -, hc⟩ := mem_filter.mp hu
  by_contra hlt
  push Not at hlt
  have hsub : (pruned P κ).filter (fun a => dist a u = ρ) ⊆ Incidence.onCircle P (u, ρ) := by
    intro a ha
    obtain ⟨ha, hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨pruned_subset P κ ha, hd⟩
  obtain ⟨a, ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  obtain ⟨ha, hd⟩ := mem_filter.mp ha
  have hau : a ≠ u := by
    rintro rfl
    rw [dist_self] at hd
    exact absurd hd hρ.ne
  have hcirc : (u, ρ) ∈ Incidence.circlesOf P :=
    mem_image.mpr ⟨(u, a), mem_offDiag.mpr ⟨huP, pruned_subset P κ ha, hau.symm⟩, by rw [hd]⟩
  exact hc (mem_image.mpr ⟨(u, ρ), mem_filter.mpr ⟨hcirc, lt_of_lt_of_le hlt (card_le_card hsub)⟩,
    rfl⟩)

end LeanAportes.Erdos1208.Sidon

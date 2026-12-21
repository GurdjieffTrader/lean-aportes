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

public import LeanAportes.Erdos1208.Sidon.Local

@[expose] public section

/-! # Expected number of bad configurations in a random sample

For the system of distance coincidences on `Q` with threshold `t`, and `W` a bound for the pair degrees,
`Σ_{X bad} p^|X| ≤ p² #richPairs + p³ #isos + (12 W p⁶ + 72 κ p⁵ + 64 W B p⁹) #energy`. -/

namespace LeanAportes.Erdos1208.Sidon

open Finset Real

theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s u : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ u, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ u, f x := by
  rw [← sum_union_inter]
  have : 0 ≤ ∑ x ∈ s ∩ u, f x := sum_nonneg fun x _ => hf x
  linarith

variable {Q : Finset Point} {t : ℝ}

theorem edgesOf_two : (system Q t).edgesOf 2 = edges2 Q t := by
  ext e
  simp only [R4System.edgesOf, system, mem_filter, mem_union]
  constructor
  · rintro ⟨(h | h) | h, hc⟩
    · exact h
    · have := (mem_edges3 h).1; omega
    · have := (mem_edges4 h).1; omega
  · intro h; exact ⟨Or.inl (Or.inl h), (mem_edges2 h).1⟩

theorem edgesOf_three : (system Q t).edgesOf 3 = edges3 Q := by
  ext e
  simp only [R4System.edgesOf, system, mem_filter, mem_union]
  constructor
  · rintro ⟨(h | h) | h, hc⟩
    · have := (mem_edges2 h).1; omega
    · exact h
    · have := (mem_edges4 h).1; omega
  · intro h; exact ⟨Or.inl (Or.inr h), (mem_edges3 h).1⟩

theorem edgesOf_four : (system Q t).edgesOf 4 = edges4 Q t := by
  ext e
  simp only [R4System.edgesOf, system, mem_filter, mem_union]
  constructor
  · rintro ⟨(h | h) | h, hc⟩
    · have := (mem_edges2 h).1; omega
    · have := (mem_edges3 h).1; omega
    · exact h
  · intro h; exact ⟨Or.inr h, (mem_edges4 h).1⟩

theorem card_edges4_le : (edges4 Q t).card ≤ (energySet Q).card :=
  card_image_le.trans (card_le_card (quads_subset Q t))

/-- Two distinct 4-edges share at most three points. -/
theorem card_inter_le_three {e f : Finset Point} (he : e ∈ edges4 Q t) (hf : f ∈ edges4 Q t)
    (hne : e ≠ f) : (e ∩ f).card ≤ 3 := by
  have hce := (mem_edges4 he).1
  have hcf := (mem_edges4 hf).1
  by_contra h
  have h1 : e ∩ f = e := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : e ⊆ f := h1 ▸ inter_subset_right
  exact hne (eq_of_subset_of_card_le h2 (by omega))

/-- Sum over the 4-edges of the ordered pairs in them. -/
theorem sum_pairDeg :
    ∑ xy ∈ Q.offDiag, (pairDeg Q t xy.1 xy.2 : ℝ) = 12 * (edges4 Q t).card := by
  have : ∑ xy ∈ Q.offDiag, pairDeg Q t xy.1 xy.2 = ∑ _e ∈ edges4 Q t, 12 := by
    simp only [pairDeg, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hc, hsub⟩ := mem_edges4 he
    rw [← card_filter]
    have : Q.offDiag.filter (fun xy => xy.1 ∈ e ∧ xy.2 ∈ e) = e.offDiag := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_offDiag]
      constructor
      · rintro ⟨⟨-, -, h⟩, hx, hy⟩; exact ⟨hx, hy, h⟩
      · rintro ⟨hx, hy, h⟩; exact ⟨⟨hsub hx, hsub hy, h⟩, hx, hy⟩
    rw [this, offDiag_card, hc]
  rw [← Nat.cast_sum, this, sum_const, smul_eq_mul]
  push_cast; ring

theorem sum_pairDeg_left (y : Point) :
    ∑ x ∈ Q, (pairDeg Q t x y : ℝ) = 4 * deg Q t y := by
  have : ∑ x ∈ Q, pairDeg Q t x y = ∑ _e ∈ (edges4 Q t).filter (fun e => y ∈ e), 4 := by
    simp only [pairDeg, card_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hc, hsub⟩ := mem_edges4 he
    by_cases hy : y ∈ e
    · rw [ite_eq_left hy, ← card_filter]
      have : Q.filter (fun x => x ∈ e ∧ y ∈ e) = e := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => h.2.1, fun h => ⟨hsub h, h, hy⟩⟩
      rw [this, hc]
    · rw [ite_eq_right hy]
      exact sum_eq_zero fun x _ => ite_eq_right (fun h => hy h.2)
  rw [← Nat.cast_sum, this, sum_const, smul_eq_mul, deg]
  push_cast; ring

theorem sum_deg : ∑ y ∈ Q, (deg Q t y : ℝ) = 4 * (edges4 Q t).card := by
  have : ∑ y ∈ Q, deg Q t y = ∑ _e ∈ edges4 Q t, 4 := by
    simp only [deg, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hc, hsub⟩ := mem_edges4 he
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, hc]
  rw [← Nat.cast_sum, this, sum_const, smul_eq_mul]
  push_cast; ring

/-- Pairs of distinct 4-edges sharing three points. -/
theorem card_overlapping_three_le {κ : ℕ}
    (hκ : ∀ u ∈ Q, ∀ ρ : ℝ, 0 < ρ → (Q.filter fun a => dist a u = ρ).card ≤ κ) :
    ((((system Q t).overlapping.filter fun q => 3 ≤ (q.1 ∩ q.2).card).card : ℕ) : ℝ) ≤
      72 * κ * (edges4 Q t).card := by
  set O3 := (system Q t).overlapping.filter fun q => 3 ≤ (q.1 ∩ q.2).card
  have hO : ∀ q ∈ O3, q.1 ∈ edges4 Q t ∧ q.2 ∈ edges4 Q t ∧ q.1 ≠ q.2 ∧ 3 ≤ (q.1 ∩ q.2).card := by
    intro q hq
    simp only [O3, R4System.overlapping, edgesOf_four, mem_filter, mem_product] at hq
    exact ⟨hq.1.1.1, hq.1.1.2, hq.1.2.1, hq.2⟩
  have hfib : ∀ e ∈ edges4 Q t, (O3.filter fun q => q.1 = e).card ≤ 72 * κ := by
    intro e he
    obtain ⟨hce, hsub⟩ := mem_edges4 he
    set Z := (e.powersetCard 3 ×ˢ edges4 Q t).filter fun w => w.1 ⊆ w.2
    have h1 : (O3.filter fun q => q.1 = e).card ≤ Z.card :=
      card_le_card_of_injOn (fun q => (q.1 ∩ q.2, q.2)) (fun q hq => by
          obtain ⟨hq1, hq2⟩ := mem_filter.mp (mem_coe.mp hq)
          obtain ⟨he', hf, hne, h3⟩ := hO q hq1
          have h3' := card_inter_le_three he' hf hne
          have hsubE : q.1 ∩ q.2 ⊆ e := hq2 ▸ inter_subset_left
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hsubE, ?_⟩, hf⟩,
            inter_subset_right⟩)
          show (q.1 ∩ q.2).card = 3
          omega)
        (fun q hq q' hq' h => by
          obtain ⟨-, h1⟩ := mem_filter.mp (mem_coe.mp hq)
          obtain ⟨-, h1'⟩ := mem_filter.mp (mem_coe.mp hq')
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (h1.trans h1'.symm) h.2)
    have h2 : Z.card ≤ ∑ S ∈ e.powersetCard 3, setDeg Q t S := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := e.powersetCard 3)
        (fun w hw => (mem_product.mp (mem_filter.mp hw).1).1)]
      refine sum_le_sum fun S _ => card_le_card_of_injOn Prod.snd (fun w hw => by
          obtain ⟨hw1, hw2⟩ := mem_filter.mp (mem_coe.mp hw)
          obtain ⟨hw3, hsf⟩ := mem_filter.mp hw1
          exact mem_coe.mpr (mem_filter.mpr ⟨(mem_product.mp hw3).2, hw2 ▸ hsf⟩))
        (fun w hw w' hw' h => Prod.ext ((mem_filter.mp (mem_coe.mp hw)).2.trans
          (mem_filter.mp (mem_coe.mp hw')).2.symm) h)
    have h3 : ∑ S ∈ e.powersetCard 3, setDeg Q t S ≤ ∑ _S ∈ e.powersetCard 3, 18 * κ :=
      sum_le_sum fun S hS => by
        obtain ⟨hSe, hS3⟩ := mem_powersetCard.mp hS
        exact setDeg_le hκ (hSe.trans hsub) hS3
    rw [sum_const, card_powersetCard, hce, smul_eq_mul] at h3
    have : Nat.choose 4 3 = 4 := by decide
    rw [this] at h3
    omega
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := edges4 Q t) (fun q hq => (hO q hq).1)]
  push_cast
  calc ∑ e ∈ edges4 Q t, ((O3.filter fun q => q.1 = e).card : ℝ)
      ≤ ∑ _e ∈ edges4 Q t, (72 * κ : ℝ) := sum_le_sum fun e he => by exact_mod_cast hfib e he
    _ = 72 * κ * (edges4 Q t).card := by rw [sum_const, nsmul_eq_mul]; ring

theorem pairDeg_comm (x y : Point) : pairDeg Q t x y = pairDeg Q t y x := by
  simp only [pairDeg, and_comm]

variable {W : ℝ} (hW0 : 0 ≤ W) (hW : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (pairDeg Q t x y : ℝ) ≤ W)
include hW0 hW

omit hW0 in
/-- Pairs of distinct 4-edges sharing at least two points. -/
theorem card_overlapping_le :
    ((system Q t).overlapping.card : ℝ) ≤ 12 * W * (edges4 Q t).card := by
  set O := (system Q t).overlapping
  have hO : ∀ q ∈ O, q.1 ∈ edges4 Q t ∧ q.2 ∈ edges4 Q t ∧ q.1 ≠ q.2 ∧ 2 ≤ (q.1 ∩ q.2).card := by
    intro q hq
    simp only [O, R4System.overlapping, edgesOf_four, mem_filter, mem_product] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
  -- each overlapping pair contains an ordered pair of distinct points in both edges
  have h1 : (O.card : ℝ) ≤ ∑ q ∈ O, ((Q.offDiag.filter fun xy => (xy.1 ∈ q.1 ∧ xy.2 ∈ q.1) ∧
      (xy.1 ∈ q.2 ∧ xy.2 ∈ q.2)).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨he, -, -, h2⟩ := hO q hq
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (q.1 ∩ q.2).card by omega)
    have hsub := (mem_edges4 he).2
    have hx' := mem_inter.mp hx
    have hy' := mem_inter.mp hy
    have : 0 < (Q.offDiag.filter fun xy => (xy.1 ∈ q.1 ∧ xy.2 ∈ q.1) ∧
        (xy.1 ∈ q.2 ∧ xy.2 ∈ q.2)).card :=
      card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hsub hx'.1, hsub hy'.1, hxy⟩,
        ⟨hx'.1, hy'.1⟩, ⟨hx'.2, hy'.2⟩⟩⟩
    simp only [Nat.cast_one]
    exact_mod_cast this
  have h2 : ∑ q ∈ O, ((Q.offDiag.filter fun xy => (xy.1 ∈ q.1 ∧ xy.2 ∈ q.1) ∧
      (xy.1 ∈ q.2 ∧ xy.2 ∈ q.2)).card : ℝ) ≤
      ∑ xy ∈ Q.offDiag, (pairDeg Q t xy.1 xy.2 : ℝ) ^ 2 := by
    have e1 : ∀ q : Finset Point × Finset Point, ((Q.offDiag.filter fun xy => (xy.1 ∈ q.1 ∧ xy.2 ∈ q.1) ∧
        (xy.1 ∈ q.2 ∧ xy.2 ∈ q.2)).card : ℝ) = ∑ xy ∈ Q.offDiag,
          (if (xy.1 ∈ q.1 ∧ xy.2 ∈ q.1) ∧ (xy.1 ∈ q.2 ∧ xy.2 ∈ q.2) then 1 else 0) := by
      intro q; rw [card_filter]; push_cast; rfl
    simp_rw [e1]
    rw [sum_comm]
    refine sum_le_sum fun xy _ => ?_
    have hsub : O.filter (fun q => (xy.1 ∈ q.1 ∧ xy.2 ∈ q.1) ∧ (xy.1 ∈ q.2 ∧ xy.2 ∈ q.2)) ⊆
        ((edges4 Q t).filter fun e => xy.1 ∈ e ∧ xy.2 ∈ e) ×ˢ
          ((edges4 Q t).filter fun e => xy.1 ∈ e ∧ xy.2 ∈ e) := by
      intro q hq
      obtain ⟨hq, h1, h2⟩ := mem_filter.mp hq
      obtain ⟨he, hf, -⟩ := hO q hq
      exact mem_product.mpr ⟨mem_filter.mpr ⟨he, h1⟩, mem_filter.mpr ⟨hf, h2⟩⟩
    rw [sum_boole]
    have := card_le_card hsub
    rw [card_product] at this
    simp only [pairDeg]
    rw [sq]
    exact_mod_cast this
  have h3 : ∑ xy ∈ Q.offDiag, (pairDeg Q t xy.1 xy.2 : ℝ) ^ 2 ≤
      ∑ xy ∈ Q.offDiag, W * (pairDeg Q t xy.1 xy.2 : ℝ) := by
    refine sum_le_sum fun xy hxy => ?_
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hW _ hx _ hy hne) (Nat.cast_nonneg _)
  rw [← mul_sum, sum_pairDeg] at h3
  linarith

/-- Linear triangles of 4-edges. -/
theorem card_triangles_le {B : ℝ} (hB : ∀ x ∈ Q, (deg Q t x : ℝ) ≤ B) :
    ((system Q t).triangles.card : ℝ) ≤ 64 * W * B * (edges4 Q t).card := by
  set Tr := (system Q t).triangles
  have hT : ∀ s ∈ Tr, s.1.1 ∈ edges4 Q t ∧ s.1.2.1 ∈ edges4 Q t ∧ s.1.2.2 ∈ edges4 Q t ∧
      s.2.1 ∈ Q ∧ s.2.2.1 ∈ Q ∧ s.2.2.2 ∈ Q ∧ s.2.1 ≠ s.2.2.2 ∧
      s.2.1 ∈ s.1.1 ∧ s.2.1 ∈ s.1.2.1 ∧ s.2.2.1 ∈ s.1.2.1 ∧ s.2.2.1 ∈ s.1.2.2 ∧
      s.2.2.2 ∈ s.1.2.2 ∧ s.2.2.2 ∈ s.1.1 := by
    intro s hs
    simp only [Tr, R4System.triangles, edgesOf_four, mem_filter, mem_product] at hs
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, -, -, -, -, -, h7, h8, h9, h10, h11, h12, h13, -⟩ := hs
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  set QQ := Q ×ˢ Q ×ˢ Q
  set E : Point → Point → Finset (Finset Point) := fun x y =>
    (edges4 Q t).filter fun e => x ∈ e ∧ y ∈ e
  -- fibers over the three cycle points
  have h1 : (Tr.card : ℝ) ≤ ∑ v ∈ QQ.filter (fun v => v.1 ≠ v.2.2),
      (pairDeg Q t v.1 v.2.2 : ℝ) * pairDeg Q t v.1 v.2.1 * pairDeg Q t v.2.1 v.2.2 := by
    rw [card_eq_sum_card_fiberwise (f := fun s => s.2) (t := QQ.filter (fun v => v.1 ≠ v.2.2))
      (fun s hs => by
        obtain ⟨-, -, -, h4, h5, h6, h7, -⟩ := hT s hs
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h4, mem_product.mpr ⟨h5, h6⟩⟩, h7⟩)]
    push_cast
    refine sum_le_sum fun v _ => ?_
    have : (Tr.filter fun s => s.2 = v).card ≤
        (E v.1 v.2.2 ×ˢ E v.1 v.2.1 ×ˢ E v.2.1 v.2.2).card :=
      card_le_card_of_injOn (fun s => s.1) (fun s hs => by
          obtain ⟨hs1, hs2⟩ := mem_filter.mp (mem_coe.mp hs)
          subst hs2
          obtain ⟨h1, h2, h3, -, -, -, -, h8, h9, h10, h11, h12, h13⟩ := hT s hs1
          exact mem_product.mpr ⟨mem_filter.mpr ⟨h1, h8, h13⟩, mem_product.mpr
            ⟨mem_filter.mpr ⟨h2, h9, h10⟩, mem_filter.mpr ⟨h3, h11, h12⟩⟩⟩)
        (fun s hs s' hs' h => Prod.ext h ((mem_filter.mp (mem_coe.mp hs)).2.trans
          (mem_filter.mp (mem_coe.mp hs')).2.symm))
    rw [card_product, card_product] at this
    simp only [pairDeg]
    rw [mul_assoc]
    exact_mod_cast this
  have h2 : ∑ v ∈ QQ.filter (fun v => v.1 ≠ v.2.2),
      (pairDeg Q t v.1 v.2.2 : ℝ) * pairDeg Q t v.1 v.2.1 * pairDeg Q t v.2.1 v.2.2 ≤
      ∑ v ∈ QQ, W * ((pairDeg Q t v.1 v.2.1 : ℝ) * pairDeg Q t v.2.1 v.2.2) := by
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun v _ _ => ?_)
    · obtain ⟨hv, hne⟩ := mem_filter.mp hv
      obtain ⟨h1, h2, h3⟩ : v.1 ∈ Q ∧ v.2.1 ∈ Q ∧ v.2.2 ∈ Q := by
        simp only [QQ, mem_product] at hv; exact hv
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hW _ h1 _ h3 hne) (by positivity)
    · positivity
  have h3 : ∑ v ∈ QQ, W * ((pairDeg Q t v.1 v.2.1 : ℝ) * pairDeg Q t v.2.1 v.2.2) =
      W * ∑ y ∈ Q, (∑ x ∈ Q, (pairDeg Q t x y : ℝ)) * (∑ z ∈ Q, (pairDeg Q t z y : ℝ)) := by
    rw [← mul_sum]
    congr 1
    simp only [QQ]
    rw [sum_product]
    simp_rw [sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [pairDeg_comm y z]
  have h4 : ∑ y ∈ Q, (∑ x ∈ Q, (pairDeg Q t x y : ℝ)) * (∑ z ∈ Q, (pairDeg Q t z y : ℝ)) ≤
      64 * B * (edges4 Q t).card := by
    simp_rw [sum_pairDeg_left]
    calc ∑ y ∈ Q, 4 * (deg Q t y : ℝ) * (4 * deg Q t y)
        ≤ ∑ y ∈ Q, 16 * B * (deg Q t y : ℝ) := sum_le_sum fun y hy => by
          have := hB y hy
          have : (0 : ℝ) ≤ deg Q t y := Nat.cast_nonneg _
          nlinarith
      _ = 64 * B * (edges4 Q t).card := by rw [← mul_sum, sum_deg]; ring
  have h5 := mul_le_mul_of_nonneg_left h4 hW0
  calc (Tr.card : ℝ) ≤ _ := h1.trans h2
    _ = _ := h3
    _ ≤ _ := h5
    _ = 64 * W * B * (edges4 Q t).card := by ring

/-- **Expected bad configurations.** -/
theorem bad_sum_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Q, (deg Q t x : ℝ) ≤ B) {κ : ℕ}
    (hκ : ∀ u ∈ Q, ∀ ρ : ℝ, 0 < ρ → (Q.filter fun a => dist a u = ρ).card ≤ κ) :
    ∑ X ∈ (system Q t).badSets, p ^ X.card ≤ p ^ 2 * (richPairs Q t).card + p ^ 3 * (isos Q).card +
      (p ^ 6 * (12 * W) + p ^ 5 * (72 * κ) + p ^ 9 * (64 * W * B)) * (energySet Q).card := by
  have hf : ∀ X : Finset Point, 0 ≤ p ^ X.card := fun X => pow_nonneg hp0 _
  set O := (system Q t).overlapping
  set Tr := (system Q t).triangles
  unfold R4System.badSets
  rw [edgesOf_two, edgesOf_three]
  refine (sum_union_le_of_nonneg _ _ hf).trans ?_
  have hE2 : ∑ X ∈ edges2 Q t, p ^ X.card ≤ p ^ 2 * (richPairs Q t).card := by
    rw [sum_congr rfl fun X hX => by rw [(mem_edges2 hX).1], sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_image_le) (pow_nonneg hp0 _)
  have hE3 : ∑ X ∈ edges3 Q, p ^ X.card ≤ p ^ 3 * (isos Q).card := by
    rw [sum_congr rfl fun X hX => by rw [(mem_edges3 hX).1], sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_image_le) (pow_nonneg hp0 _)
  have hO : ∑ X ∈ O.image (fun q => q.1 ∪ q.2), p ^ X.card ≤
      p ^ 6 * O.card + p ^ 5 * ((O.filter fun q => 3 ≤ (q.1 ∩ q.2).card).card : ℕ) := by
    refine (sum_image_le_of_nonneg fun X _ => hf X).trans ?_
    have hq : ∀ q ∈ O, p ^ (q.1 ∪ q.2).card ≤
        p ^ 6 + (if 3 ≤ (q.1 ∩ q.2).card then p ^ 5 else 0) := by
      intro q hq
      simp only [O, R4System.overlapping, edgesOf_four, mem_filter, mem_product] at hq
      obtain ⟨⟨he, hf'⟩, hne, h2⟩ := hq
      have h3 := card_inter_le_three he hf' hne
      have hu := card_union_add_card_inter q.1 q.2
      rw [(mem_edges4 he).1, (mem_edges4 hf').1] at hu
      have h65 : 0 ≤ p ^ 6 := pow_nonneg hp0 _
      by_cases hc : 3 ≤ (q.1 ∩ q.2).card
      · rw [ite_eq_left hc, show (q.1 ∪ q.2).card = 5 by omega]; linarith
      · rw [ite_eq_right hc, show (q.1 ∪ q.2).card = 6 by omega]; linarith
    refine (sum_le_sum hq).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, ← sum_filter, sum_const]
    simp only [nsmul_eq_mul]
    ring
  have hTr : ∑ X ∈ Tr.image (fun s => s.1.1 ∪ s.1.2.1 ∪ s.1.2.2), p ^ X.card ≤ p ^ 9 * Tr.card := by
    refine (sum_image_le_of_nonneg fun X _ => hf X).trans ?_
    have hs : ∀ s ∈ Tr, p ^ (s.1.1 ∪ s.1.2.1 ∪ s.1.2.2).card ≤ p ^ 9 := by
      intro s hs
      simp only [Tr, R4System.triangles, edgesOf_four, mem_filter, mem_product] at hs
      obtain ⟨⟨⟨he, hf', hg⟩, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3⟩ := hs
      refine pow_le_pow_of_le_one hp0 hp1 ?_
      have hce := (mem_edges4 he).1
      have hcf := (mem_edges4 hf').1
      have hcg := (mem_edges4 hg).1
      have hu1 := card_union_add_card_inter s.1.1 s.1.2.1
      have hu2 := card_union_add_card_inter (s.1.1 ∪ s.1.2.1) s.1.2.2
      have hi : ((s.1.1 ∪ s.1.2.1) ∩ s.1.2.2).card ≤ 2 := by
        have : (s.1.1 ∪ s.1.2.1) ∩ s.1.2.2 ⊆ (s.1.1 ∩ s.1.2.2) ∪ (s.1.2.1 ∩ s.1.2.2) := by
          intro v hv
          simp only [mem_inter, mem_union] at hv ⊢
          tauto
        have := (card_le_card this).trans (card_union_le _ _)
        omega
      omega
    refine (sum_le_sum hs).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hcO := card_overlapping_le hW
  have hcO3 := card_overlapping_three_le (t := t) hκ
  have hcT := card_triangles_le hW0 hW hB
  have hE := card_edges4_le (Q := Q) (t := t)
  have hE' : ((edges4 Q t).card : ℝ) ≤ (energySet Q).card := by exact_mod_cast hE
  have hp5 : 0 ≤ p ^ 5 := pow_nonneg hp0 _
  have hp6 : 0 ≤ p ^ 6 := pow_nonneg hp0 _
  have hp9 : 0 ≤ p ^ 9 := pow_nonneg hp0 _
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hU := sum_union_le_of_nonneg (edges2 Q t ∪ edges3 Q) (O.image fun q => q.1 ∪ q.2) hf
  have hU2 := sum_union_le_of_nonneg (edges2 Q t) (edges3 Q) hf
  have k1 : p ^ 6 * (O.card : ℝ) ≤ p ^ 6 * (12 * W) * (energySet Q).card := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hcO.trans ?_) hp6
    exact mul_le_mul_of_nonneg_left hE' (by positivity)
  have k2 : p ^ 5 * (((O.filter fun q => 3 ≤ (q.1 ∩ q.2).card).card : ℕ) : ℝ) ≤
      p ^ 5 * (72 * κ) * (energySet Q).card := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hcO3.trans ?_) hp5
    exact mul_le_mul_of_nonneg_left hE' (by positivity)
  have k3 : p ^ 9 * (Tr.card : ℝ) ≤ p ^ 9 * (64 * W * B) * (energySet Q).card := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (hcT.trans ?_) hp9
    exact mul_le_mul_of_nonneg_left hE' (by positivity)
  linarith

end LeanAportes.Erdos1208.Sidon

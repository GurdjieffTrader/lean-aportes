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

public import LeanAportes.Erdos1208.Sidon.Graph

@[expose] public section

/-! # Local degrees of the system of distance coincidences

Through two points pass at most `t + (T(x) + T(y))/2 + |Q|` of the 4-edges, where `T(x)` counts the
isosceles triangles with apex `x`; through a point, at most as many 4-edges as ordered triples `(a, b, c)`
with `|xa| = |bc|`; through three points, at most `18 κ`, where `κ` bounds the points of `Q` on a circle
centered at a point of `Q`. -/

namespace LeanAportes.Erdos1208.Sidon

open Finset Real

/-- The 4-set of a quadruple. -/
noncomputable def quadSet (z : (Point × Point) × (Point × Point)) : Finset Point := {z.1.1, z.1.2, z.2.1, z.2.2}

/-- 4-edges through `x` and `y`. -/
noncomputable def pairDeg (Q : Finset Point) (t : ℝ) (x y : Point) : ℕ :=
  ((edges4 Q t).filter fun e => x ∈ e ∧ y ∈ e).card

/-- 4-edges through `x`. -/
noncomputable def deg (Q : Finset Point) (t : ℝ) (x : Point) : ℕ :=
  ((edges4 Q t).filter fun e => x ∈ e).card

/-- 4-edges containing `S`. -/
noncomputable def setDeg (Q : Finset Point) (t : ℝ) (S : Finset Point) : ℕ :=
  ((edges4 Q t).filter fun e => S ⊆ e).card

/-- Isosceles triangles with apex `x`. -/
noncomputable def isoAt (Q : Finset Point) (x : Point) : ℕ := ((isos Q).filter fun s => s.1 = x).card

/-- Ordered quadruples `((a, b), (c, d))` with `|ab| = |cd|`. -/
noncomputable def energySet (Q : Finset Point) : Finset ((Point × Point) × (Point × Point)) :=
  (Q.offDiag ×ˢ Q.offDiag).filter fun z => dist z.1.1 z.1.2 = dist z.2.1 z.2.2

/-- Ordered quadruples starting at `x`. -/
noncomputable def energyAt (Q : Finset Point) (x : Point) : ℕ :=
  ((energySet Q).filter fun z => z.1.1 = x).card

theorem quads_subset (Q : Finset Point) (t : ℝ) : quads Q t ⊆ energySet Q := fun _ hz =>
  mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.1⟩

theorem mem_quads_iff {Q : Finset Point} {t : ℝ} {a b c d : Point} :
    ((a, b), (c, d)) ∈ quads Q t ↔ (a ∈ Q ∧ b ∈ Q ∧ a ≠ b) ∧ (c ∈ Q ∧ d ∈ Q ∧ c ≠ d) ∧
      dist a b = dist c d ∧ (rep Q (dist a b) : ℝ) ≤ t ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  simp only [quads, mem_filter, mem_product, mem_offDiag]
  tauto

theorem quad_perm {Q : Finset Point} {t : ℝ} {a b c d : Point} (h : ((a, b), (c, d)) ∈ quads Q t) :
    ((b, a), (c, d)) ∈ quads Q t ∧ ((a, b), (d, c)) ∈ quads Q t ∧ ((c, d), (a, b)) ∈ quads Q t := by
  rw [mem_quads_iff] at h
  obtain ⟨⟨ha, hb, hab⟩, ⟨hc, hd, hcd⟩, h1, h2, hac, had, hbc, hbd⟩ := h
  refine ⟨mem_quads_iff.mpr ⟨⟨hb, ha, hab.symm⟩, ⟨hc, hd, hcd⟩, ?_, ?_, hbc, hbd, hac, had⟩,
    mem_quads_iff.mpr ⟨⟨ha, hb, hab⟩, ⟨hd, hc, hcd.symm⟩, ?_, h2, had, hac, hbd, hbc⟩,
    mem_quads_iff.mpr ⟨⟨hc, hd, hcd⟩, ⟨ha, hb, hab⟩, h1.symm, ?_, hac.symm, hbc.symm, had.symm,
      hbd.symm⟩⟩
  · rw [dist_comm]; exact h1
  · rw [dist_comm]; exact h2
  · rw [dist_comm d c]; exact h1
  · rw [← h1]; exact h2

/-- A 4-edge through distinct `x` and `y` comes from a quadruple starting at `x`, with `y` second or
third. -/
theorem exists_quad_pair {Q : Finset Point} {t : ℝ} {e : Finset Point} (he : e ∈ edges4 Q t)
    {x y : Point} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    ∃ z ∈ quads Q t, z.1.1 = x ∧ (z.1.2 = y ∨ z.2.1 = y) ∧ e = quadSet z := by
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hz, rfl⟩ := mem_image.mp he
  obtain ⟨h1, h2, h3⟩ := quad_perm hz
  obtain ⟨h4, -, -⟩ := quad_perm h2
  obtain ⟨-, h5, h6⟩ := quad_perm h3
  obtain ⟨h7, -, -⟩ := quad_perm h6
  obtain ⟨-, h8, -⟩ := quad_perm h1
  obtain ⟨-, h9, -⟩ := quad_perm h7
  obtain ⟨h10, -, -⟩ := quad_perm h3
  obtain ⟨h11, -, -⟩ := quad_perm h5
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact ⟨_, hz, rfl, Or.inl rfl, rfl⟩
    | exact ⟨_, hz, rfl, Or.inr rfl, rfl⟩
    | refine ⟨_, h2, rfl, Or.inr rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h1, rfl, Or.inl rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h1, rfl, Or.inr rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h8, rfl, Or.inr rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h3, rfl, Or.inl rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h3, rfl, Or.inr rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h5, rfl, Or.inr rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h10, rfl, Or.inl rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h10, rfl, Or.inr rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto
    | refine ⟨_, h11, rfl, Or.inr rfl, ?_⟩; simp only [quadSet]; ext; simp; tauto

/-- `2 #{(a, b) : f a = g b} ≤ #{(a, a') : f a = f a'} + #{(b, b') : g b = g b'}`. -/
theorem card_filter_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (f g : α → β) (U : Finset β) (hf : ∀ a ∈ s, f a ∈ U) :
    ((s ×ˢ s).filter fun ab => f ab.1 = g ab.2).card =
      ∑ ρ ∈ U, (s.filter fun a => f a = ρ).card * (s.filter fun a => g a = ρ).card := by
  rw [card_eq_sum_card_fiberwise (f := fun ab => f ab.1) (t := U)
    (fun ab hab => hf _ (mem_product.mp (mem_filter.mp hab).1).1)]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h⟩, h'⟩
    exact ⟨⟨ha, h'⟩, hb, h.symm.trans h'⟩
  · rintro ⟨⟨ha, h1⟩, hb, h2⟩
    exact ⟨⟨⟨ha, hb⟩, h1.trans h2.symm⟩, h1⟩

theorem two_mul_card_cross_le {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (f g : α → β) :
    2 * ((s ×ˢ s).filter fun ab => f ab.1 = g ab.2).card ≤
      ((s ×ˢ s).filter fun ab => f ab.1 = f ab.2).card +
        ((s ×ˢ s).filter fun ab => g ab.1 = g ab.2).card := by
  set U := s.image f ∪ s.image g
  have hf : ∀ a ∈ s, f a ∈ U := fun a ha => mem_union_left _ (mem_image_of_mem f ha)
  have hg : ∀ a ∈ s, g a ∈ U := fun a ha => mem_union_right _ (mem_image_of_mem g ha)
  rw [card_filter_eq_sum s f g U hf, card_filter_eq_sum s f f U hf, card_filter_eq_sum s g g U hg,
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ρ _ => ?_
  set u := (s.filter fun a => f a = ρ).card
  set v := (s.filter fun a => g a = ρ).card
  have : (2 * (u * v) : ℤ) ≤ u * u + v * v := by nlinarith [sq_nonneg ((u : ℤ) - v)]
  exact_mod_cast this

/-- Pairs at equal distance from `x`: the diagonal and the isosceles triangles with apex `x`. -/
theorem card_equidistant_le {Q : Finset Point} {x : Point} (hx : x ∈ Q) :
    ((Q ×ˢ Q).filter fun ab => dist x ab.1 = dist x ab.2).card ≤ isoAt Q x + Q.card := by
  have hsub : ((Q ×ˢ Q).filter fun ab => dist x ab.1 = dist x ab.2) ⊆
      ((isos Q).filter fun s => s.1 = x).image (fun s => (s.2.1, s.2.2)) ∪ Q.diag := by
    rintro ⟨a, b⟩ hab
    simp only [mem_filter, mem_product] at hab
    obtain ⟨⟨ha, hb⟩, h⟩ := hab
    by_cases hab : a = b
    · exact mem_union_right _ (mem_diag.mpr ⟨ha, hab⟩)
    · have hxa : x ≠ a := by
        rintro rfl
        rw [dist_self] at h
        exact hab (dist_eq_zero.mp h.symm)
      have hxb : x ≠ b := by
        rintro rfl
        rw [dist_self] at h
        exact hab (dist_eq_zero.mp h).symm
      refine mem_union_left _ (mem_image.mpr ⟨(x, a, b), ?_, rfl⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_offDiag.mpr ⟨ha, hb, hab⟩⟩,
        hxa, hxb, h⟩, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ isoAt Q x + Q.card := by
        rw [diag_card]
        exact Nat.add_le_add_right card_image_le _

/-- **Pair degree.** -/
theorem pairDeg_le {Q : Finset Point} {t : ℝ} (ht : 0 ≤ t) {x y : Point} (hx : x ∈ Q) (hy : y ∈ Q)
    (hxy : x ≠ y) :
    (pairDeg Q t x y : ℝ) ≤ t + ((isoAt Q x : ℝ) + isoAt Q y) / 2 + Q.card := by
  set S1 := (quads Q t).filter fun z => z.1.1 = x ∧ z.1.2 = y
  set S2 := (quads Q t).filter fun z => z.1.1 = x ∧ z.2.1 = y
  have hsub : ((edges4 Q t).filter fun e => x ∈ e ∧ y ∈ e) ⊆ (S1 ∪ S2).image quadSet := by
    intro e he
    obtain ⟨he, hxe, hye⟩ := mem_filter.mp he
    obtain ⟨z, hz, h1, h2, rfl⟩ := exists_quad_pair he hxe hye hxy
    refine mem_image.mpr ⟨z, ?_, rfl⟩
    rcases h2 with h2 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h1, h2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, h1, h2⟩)
  have hD : pairDeg Q t x y ≤ S1.card + S2.card :=
    (card_le_card hsub).trans (card_image_le.trans (card_union_le _ _))
  have hS1 : (S1.card : ℝ) ≤ t := by
    rcases S1.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
    · rw [h0, card_empty, Nat.cast_zero]; exact ht
    · obtain ⟨hzq, h1, h2⟩ := mem_filter.mp hz
      have hrep : (rep Q (dist x y) : ℝ) ≤ t := by
        have := (mem_filter.mp hzq).2.2.1
        rwa [h1, h2] at this
      refine le_trans ?_ hrep
      exact_mod_cast card_le_card_of_injOn (fun z : (Point × Point) × (Point × Point) => z.2) (fun w hw => by
          obtain ⟨hwq, h1, h2⟩ := mem_filter.mp hw
          have := mem_filter.mp hwq
          refine mem_filter.mpr ⟨(mem_product.mp this.1).2, ?_⟩
          rw [← h1, ← h2]; exact this.2.1.symm)
        (fun w hw w' hw' h => by
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hw
          obtain ⟨-, h1', h2'⟩ := mem_filter.mp hw'
          exact Prod.ext (Prod.ext (h1.trans h1'.symm) (h2.trans h2'.symm)) h)
  have hS2 : 2 * S2.card ≤ isoAt Q x + isoAt Q y + 2 * Q.card := by
    have h1 : S2.card ≤ ((Q ×ˢ Q).filter fun ab => dist x ab.1 = dist y ab.2).card :=
      card_le_card_of_injOn (fun z => (z.1.2, z.2.2)) (fun w hw => by
          obtain ⟨hwq, h1, h2⟩ := mem_filter.mp hw
          have := (mem_quads_iff (a := w.1.1) (b := w.1.2) (c := w.2.1) (d := w.2.2)).mp hwq
          refine mem_filter.mpr ⟨mem_product.mpr ⟨this.1.2.1, this.2.1.2.1⟩, ?_⟩
          rw [← h1, ← h2]; exact this.2.2.1)
        (fun w hw w' hw' h => by
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hw
          obtain ⟨-, h1', h2'⟩ := mem_filter.mp hw'
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext (h1.trans h1'.symm) h.1) (Prod.ext (h2.trans h2'.symm) h.2))
    have h2 := two_mul_card_cross_le Q (fun a => dist x a) (fun b => dist y b)
    have h3 := card_equidistant_le hx
    have h4 := card_equidistant_le hy
    omega
  have hS2' : (S2.card : ℝ) ≤ ((isoAt Q x : ℝ) + isoAt Q y) / 2 + Q.card := by
    have : (2 * S2.card : ℝ) ≤ isoAt Q x + isoAt Q y + 2 * Q.card := by exact_mod_cast hS2
    linarith
  have : (pairDeg Q t x y : ℝ) ≤ S1.card + S2.card := by exact_mod_cast hD
  linarith

/-- **Point degree.** -/
theorem deg_le_energyAt (Q : Finset Point) (t : ℝ) (x : Point) : deg Q t x ≤ energyAt Q x := by
  have hsub : ((edges4 Q t).filter fun e => x ∈ e) ⊆
      ((energySet Q).filter fun z => z.1.1 = x).image quadSet := by
    intro e he
    obtain ⟨he, hxe⟩ := mem_filter.mp he
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hz, rfl⟩ := mem_image.mp he
    obtain ⟨h1, -, h3⟩ := quad_perm hz
    obtain ⟨h4, -, -⟩ := quad_perm h3
    have hq := quads_subset Q t
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl | rfl | rfl
    · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hq hz, rfl⟩, rfl⟩
    · refine mem_image.mpr ⟨_, mem_filter.mpr ⟨hq h1, rfl⟩, ?_⟩
      simp only [quadSet]; ext; simp; tauto
    · refine mem_image.mpr ⟨_, mem_filter.mpr ⟨hq h3, rfl⟩, ?_⟩
      simp only [quadSet]; ext; simp; tauto
    · refine mem_image.mpr ⟨_, mem_filter.mpr ⟨hq h4, rfl⟩, ?_⟩
      simp only [quadSet]; ext; simp; tauto
  exact (card_le_card hsub).trans card_image_le

/-- A 4-edge containing a 3-set `S`: its fourth point is on a circle centered at a point of `S` whose
radius is a distance of two points of `S`. -/
theorem fourth_point {Q : Finset Point} {t : ℝ} {e S : Finset Point} (he : e ∈ edges4 Q t)
    (hS : S ⊆ e) (hS3 : S.card = 3) {a : Point} (ha : a ∈ e) (haS : a ∉ S) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ dist a u = dist v w := by
  obtain ⟨⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩, hz, rfl⟩ := mem_image.mp he
  obtain ⟨⟨-, -, h12⟩, ⟨-, -, h34⟩, hd, -, h13, h14, h23, h24⟩ := mem_quads_iff.mp hz
  have hcard : ({p1, p2, p3, p4} : Finset Point).card = 4 := card_four h12 h13 h14 h23 h24 h34
  -- every point of the edge other than `a` lies in `S`
  have hrest : ∀ q ∈ ({p1, p2, p3, p4} : Finset Point), q ≠ a → q ∈ S := by
    intro q hq hqa
    by_contra hqS
    have h1 : insert a (insert q S) ⊆ {p1, p2, p3, p4} :=
      insert_subset ha (insert_subset hq hS)
    have h2 := card_le_card h1
    rw [card_insert_of_notMem (by simp [hqa.symm, haS]), card_insert_of_notMem hqS, hS3,
      hcard] at h2
    omega
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨p2, hrest p2 (by simp) h12.symm, p3, hrest p3 (by simp) h13.symm, p4,
      hrest p4 (by simp) h14.symm, h34, hd⟩
  · exact ⟨p1, hrest p1 (by simp) h12, p3, hrest p3 (by simp) h23.symm, p4,
      hrest p4 (by simp) h24.symm, h34, (dist_comm _ _).trans hd⟩
  · exact ⟨p4, hrest p4 (by simp) h34.symm, p1, hrest p1 (by simp) h13, p2,
      hrest p2 (by simp) h23, h12, hd.symm⟩
  · exact ⟨p3, hrest p3 (by simp) h34, p1, hrest p1 (by simp) h14, p2,
      hrest p2 (by simp) h24, h12, (dist_comm _ _).trans hd.symm⟩

/-- **Degree of a 3-set.** -/
theorem setDeg_le {Q : Finset Point} {t : ℝ} {κ : ℕ}
    (hκ : ∀ u ∈ Q, ∀ ρ : ℝ, 0 < ρ → (Q.filter fun a => dist a u = ρ).card ≤ κ)
    {S : Finset Point} (hSQ : S ⊆ Q) (hS3 : S.card = 3) : setDeg Q t S ≤ 18 * κ := by
  set T := S ×ˢ S.offDiag
  set A : Point × Point × Point → Finset Point := fun s => Q.filter fun a => dist a s.1 = dist s.2.1 s.2.2
  -- the map `e ↦ the point of e outside S`
  have hmaps : ∀ e ∈ (edges4 Q t).filter (fun e => S ⊆ e), ∃ a ∈ T.biUnion A, e = insert a S := by
    intro e he
    obtain ⟨he, hSe⟩ := mem_filter.mp he
    have hc := (mem_edges4 he).1
    have : (e \ S).card = 1 := by rw [card_sdiff_of_subset hSe, hc, hS3]
    obtain ⟨a, ha⟩ := card_eq_one.mp this
    have haeS : a ∈ e \ S := by rw [ha]; exact mem_singleton_self a
    obtain ⟨hae, haS⟩ := mem_sdiff.mp haeS
    obtain ⟨u, hu, v, hv, w, hw, hvw, hd⟩ := fourth_point he hSe hS3 hae haS
    refine ⟨a, mem_biUnion.mpr ⟨(u, v, w), mem_product.mpr ⟨hu, mem_offDiag.mpr ⟨hv, hw, hvw⟩⟩,
      mem_filter.mpr ⟨(mem_edges4 he).2 hae, hd⟩⟩, ?_⟩
    ext b
    constructor
    · intro hb
      by_cases hbS : b ∈ S
      · exact mem_insert_of_mem hbS
      · have : b ∈ e \ S := mem_sdiff.mpr ⟨hb, hbS⟩
        rw [ha, mem_singleton] at this
        rw [this]; exact mem_insert_self a S
    · intro hb
      rcases mem_insert.mp hb with rfl | hb
      · exact hae
      · exact hSe hb
  have h1 : setDeg Q t S ≤ (T.biUnion A).card := by
    unfold setDeg
    have hsub : (edges4 Q t).filter (fun e => S ⊆ e) ⊆ (T.biUnion A).image fun a => insert a S := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := hmaps e he
      exact mem_image_of_mem _ ha
    exact (card_le_card hsub).trans card_image_le
  have h2 : (T.biUnion A).card ≤ ∑ s ∈ T, (A s).card := card_biUnion_le
  have h3 : ∀ s ∈ T, (A s).card ≤ κ := by
    intro s hs
    obtain ⟨hu, hvw⟩ := mem_product.mp hs
    obtain ⟨hv, hw, hne⟩ := mem_offDiag.mp hvw
    exact hκ s.1 (hSQ hu) _ (dist_pos.mpr hne)
  have h4 : T.card = 18 := by
    rw [card_product, offDiag_card, hS3]
  calc setDeg Q t S ≤ ∑ s ∈ T, (A s).card := h1.trans h2
    _ ≤ ∑ _s ∈ T, κ := sum_le_sum h3
    _ = 18 * κ := by rw [sum_const, h4, smul_eq_mul]

end LeanAportes.Erdos1208.Sidon
